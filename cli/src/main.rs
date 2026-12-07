//! `bunker`: command line for the Falcon-512 stake bunker program.

use clap::{Parser, Subcommand};
use solana_account::Account;
use solana_commitment_config::CommitmentConfig;
use solana_compute_budget_interface::ComputeBudgetInstruction;
use solana_instruction::Instruction;
use solana_keypair::{read_keypair_file, Keypair};
use solana_message::{v1, VersionedMessage};
use solana_pubkey::Pubkey;
use solana_rpc_client::rpc_client::RpcClient;
use solana_rpc_client_api::{
    client_error::{Error as ClientError, ErrorKind},
    request::{RpcError, RpcResponseErrorData},
};
use solana_signature::Signature;
use solana_signer::Signer;
use solana_stake_interface::{
    instruction as stake_ix,
    instruction::LockupArgs,
    state::{Authorized, Lockup},
};
use solana_transaction::{versioned::VersionedTransaction, Transaction};
use solana_transaction_error::TransactionError;
use stake_bunker_cli::{
    actions,
    errors::explain,
    falcon_keys::{read_pubkey, write_new, FalconKey, PK_LEN},
    hex,
    pending::{self, Pending},
    stake_acct::{decode_clock, decode_stake_meta, StakeMeta},
    state::{fingerprint, fingerprint_prepared, verify_bunker, BunkerState},
    trust::{self, Basis, Refusal, Trust, DEFAULT_PROGRAM_ID},
    tx::{bunker_pda, ix_add_key, ix_approve, ix_execute, ix_execute_with_sigs, ix_finalize, ix_init, ix_propose, with_verifier},
    NOTES,
};
use stake_bunker_core::{action_hash, approval_message, Action};
use std::path::{Path, PathBuf};

/// ComputeBudget limit for propose, approve and execute (each verifies one signature, ~150-200k CU).
const CU_SINGLE: u32 = 400_000;
/// One-shot: ~200k CU per signature plus a margin, capped at the transaction maximum.
fn cu_oneshot(sigs: usize) -> u32 {
    (200_000 * sigs as u32 + 100_000).min(1_400_000)
}
/// v1 transactions have no default for the loaded-accounts-data-size limit (unset/0 makes the
/// validator reject every transaction as MaxLoadedAccountsDataSizeExceeded). Measured on
/// solana-test-validator 4.4.2 with the worst-case account set (withdraw: stake program, our
/// program, sysvars, stake): 360000 fails, 380000 works, i.e. about 370 KB are loaded. We set
/// 512 KiB: the smallest round value with ~40% headroom for a larger stake program or a
/// future program build. `--loaded-accounts-data-size` overrides it.
const V1_LOADED_ACCOUNTS_DATA_SIZE: u32 = 512 * 1024;

#[derive(Parser)]
#[command(
    name = "bunker",
    version,
    about = "Falcon-512 approvals for a Solana stake account: the bunker PDA is the stake's lockup custodian and acts only when enough Falcon keys approve.",
    after_help = NOTES
)]
struct Cli {
    /// RPC URL (default: json_rpc_url from the Solana CLI config, else http://localhost:8899)
    #[arg(long, global = true)]
    url: Option<String>,
    /// Fee payer / initializer keypair (default: keypair_path from the Solana CLI config, else ~/.config/solana/id.json)
    #[arg(long, global = true)]
    keypair: Option<PathBuf>,
    /// The bunker program (default: the built-in id; or set BUNKER_PROGRAM_ID). Any other id is a
    /// custom program: a warning is printed, and lock-stake and migrate-custodian (as the target
    /// bunker, also when approving or running --oneshot) need --custom-program.
    #[arg(long, global = true, env = "BUNKER_PROGRAM_ID")]
    program_id: Option<Pubkey>,
    /// Acknowledge that --program-id is not the built-in program
    #[arg(long, global = true)]
    custom_program: bool,
    /// The pinned falcon-verify program, for the lean-bunker build: every instruction to the bunker
    /// program then carries it as the extra account right after the bunker. Needs --program-id.
    #[arg(long, global = true)]
    verifier: Option<Pubkey>,
    /// Trust a bunker you did not create and have no --expect-key for (a bunker handed to you
    /// can freeze your stake forever: compare the key fingerprints first)
    #[arg(long, global = true)]
    i_trust_this_bunker: bool,
    #[command(subcommand)]
    cmd: Cmd,
}

#[derive(Subcommand)]
enum Cmd {
    /// Generate a Falcon-512 key: writes <out> (secret, keep it safe) and <out>.pub
    Keygen {
        #[arg(long)]
        out: PathBuf,
    },
    /// Create, fill and finalize a bunker; saves its id to <bunker>.json
    Init {
        #[arg(long)]
        threshold: u8,
        /// Falcon public key file (.pub or a keygen file); 1 to 3 times
        #[arg(long = "key", required = true)]
        key: Vec<PathBuf>,
    },
    /// Create and delegate a stake account (no lockup yet; use lock-stake next)
    CreateStake {
        #[arg(long)]
        bunker: Pubkey,
        #[arg(long)]
        sol: f64,
        #[arg(long)]
        vote: Pubkey,
        /// Keypair that becomes staker AND withdraw key of the new stake
        #[arg(long)]
        withdrawer: PathBuf,
    },
    /// Make the bunker the stake's lockup custodian (after verifying the bunker on chain)
    LockStake {
        #[arg(long)]
        bunker: Pubkey,
        #[arg(long)]
        stake: Pubkey,
        /// The stake's withdraw key
        #[arg(long)]
        withdrawer: PathBuf,
        /// Your expected Falcon public keys; the bunker's stored keys must be exactly this set
        #[arg(long = "expect-key")]
        expect_key: Vec<PathBuf>,
    },
    /// Sign and send a Propose for an action; writes <bunker>.pending.json
    #[command(after_help = NOTES)]
    Propose {
        #[arg(long)]
        bunker: Pubkey,
        #[arg(long)]
        key: PathBuf,
        /// Only write the pending file (for `execute --oneshot`); send nothing
        #[arg(long)]
        file_only: bool,
        /// Allow dangerous-but-legal choices (e.g. withdrawing to the bunker address)
        #[arg(long, global = true)]
        force: bool,
        /// Do not ask before replacing a pending proposal that already has threshold approvals
        /// (required for that case when stdin is not a terminal)
        #[arg(long, global = true)]
        yes: bool,
        /// Pending file path (default: <bunker>.pending.json)
        #[arg(long)]
        pending: Option<PathBuf>,
        #[command(subcommand)]
        action: ActionCmd,
    },
    /// Add this key's approval to the pending proposal
    Approve {
        #[arg(long)]
        bunker: Pubkey,
        #[arg(long)]
        key: PathBuf,
        #[arg(long)]
        pending: Option<PathBuf>,
        /// Approve even though no matching pending file shows what the hash is
        #[arg(long)]
        blind: bool,
        /// Do not ask for confirmation (required when stdin is not a terminal)
        #[arg(long)]
        yes: bool,
        /// Allow actions the danger checks refuse (printed as warnings)
        #[arg(long)]
        force: bool,
        /// For a migrate-custodian action: the Falcon public keys you expect the NEW custodian
        /// bunker to hold (its stored keys must be exactly this set)
        #[arg(long = "expect-key")]
        expect_key: Vec<PathBuf>,
    },
    /// Sign the pending file's action with this key and add the signature to the file; sends
    /// nothing (collect signatures on separate devices, then `execute --oneshot`)
    #[command(after_help = NOTES)]
    Sign {
        #[arg(long)]
        bunker: Pubkey,
        #[arg(long)]
        key: PathBuf,
        #[arg(long)]
        pending: Option<PathBuf>,
        /// Do not ask for confirmation (required when stdin is not a terminal)
        #[arg(long)]
        yes: bool,
        /// Allow actions the danger checks refuse (printed as warnings)
        #[arg(long)]
        force: bool,
        /// For a migrate-custodian action: the Falcon public keys you expect the NEW custodian
        /// bunker to hold (its stored keys must be exactly this set)
        #[arg(long = "expect-key")]
        expect_key: Vec<PathBuf>,
    },
    /// Execute the pending proposal (or, with --oneshot, sign locally and send one v1 transaction)
    #[command(after_help = NOTES)]
    Execute {
        #[arg(long)]
        bunker: Pubkey,
        /// The stake's withdraw key (default: the fee payer keypair); needed for withdraw and authorize-withdrawer
        #[arg(long)]
        withdrawer: Option<PathBuf>,
        /// Send ExecuteWithSigs in one v1 transaction with threshold-many signatures: those
        /// collected in the pending file (`bunker sign`) first, then fresh ones from --key files
        #[arg(long)]
        oneshot: bool,
        /// Falcon secret key files to sign with locally (--oneshot)
        #[arg(long = "key")]
        key: Vec<PathBuf>,
        #[arg(long)]
        pending: Option<PathBuf>,
        /// Do not ask for confirmation before signing (required when stdin is not a terminal)
        #[arg(long)]
        yes: bool,
        /// Allow actions the danger checks refuse (printed as warnings)
        #[arg(long)]
        force: bool,
        /// Override the v1 loaded-accounts-data-size limit in bytes (default 524288; ~370000 are needed)
        #[arg(long)]
        loaded_accounts_data_size: Option<u32>,
        /// For a migrate-custodian action: the Falcon public keys you expect the NEW custodian
        /// bunker to hold (its stored keys must be exactly this set)
        #[arg(long = "expect-key")]
        expect_key: Vec<PathBuf>,
    },
    /// Show threshold, keys, nonce, the pending action and its approvals
    Status {
        #[arg(long)]
        bunker: Pubkey,
        #[arg(long)]
        pending: Option<PathBuf>,
    },
}

#[derive(Subcommand)]
enum ActionCmd {
    /// Withdraw lamports from a stake account (needs the quorum AND the stake's withdraw key)
    Withdraw {
        #[arg(long)]
        stake: Pubkey,
        #[arg(long)]
        to: Pubkey,
        #[arg(long)]
        lamports: u64,
    },
    /// Hand the stake's withdraw key to a new keypair (needs the quorum AND the old withdraw key)
    AuthorizeWithdrawer {
        #[arg(long)]
        stake: Pubkey,
        #[arg(long)]
        new_withdrawer: Pubkey,
    },
    /// Clear the stake's lockup (keeps the bunker as custodian)
    Unlock {
        #[arg(long)]
        stake: Pubkey,
    },
    /// Move the stake's custodian to another bunker (verified on chain first)
    MigrateCustodian {
        #[arg(long)]
        stake: Pubkey,
        #[arg(long)]
        new_custodian: Pubkey,
        #[arg(long = "expect-key")]
        expect_key: Vec<PathBuf>,
    },
    /// Replace one Falcon key slot
    ReplaceKey {
        #[arg(long)]
        index: u8,
        #[arg(long)]
        new_key: PathBuf,
    },
    /// Change the approval threshold
    SetThreshold {
        #[arg(long)]
        threshold: u8,
    },
}

type R<T> = Result<T, String>;

struct Ctx {
    rpc: RpcClient,
    program_id: Pubkey,
    verifier: Option<Pubkey>,
    payer: Keypair,
    custom_program: bool,
    custom_program_flag: bool,
    trust_flag: bool,
}

fn home() -> PathBuf {
    std::env::var_os("HOME").or_else(|| std::env::var_os("USERPROFILE")).map(PathBuf::from).unwrap_or_default()
}

fn solana_config_value(key: &str) -> Option<String> {
    let s = std::fs::read_to_string(home().join(".config/solana/cli/config.yml")).ok()?;
    s.lines().find_map(|l| {
        let v = l.strip_prefix(key)?.strip_prefix(':')?.trim().trim_matches(|c| c == '"' || c == '\'');
        (!v.is_empty()).then(|| v.to_string())
    })
}

fn read_kp(path: &Path) -> R<Keypair> {
    read_keypair_file(path).map_err(|e| format!("cannot read keypair {}: {e}", path.display()))
}

fn load_pubkeys(files: &[PathBuf]) -> R<Vec<[u8; PK_LEN]>> {
    files.iter().map(|f| read_pubkey(f).map_err(|e| format!("{}: {e}", f.display()))).collect()
}

fn load_falcon(f: &Path) -> R<FalconKey> {
    FalconKey::load(f).map_err(|e| format!("{}: {e}", f.display()))
}

/// `--verifier` makes sense only with a lean-bunker deployment's program id: refuse it without
/// `--program-id`, and with the built-in (Rust) program id, which takes no verifier account.
fn check_verifier_flag(program_id: Option<&Pubkey>, verifier: Option<&Pubkey>) -> R<()> {
    match (verifier, program_id) {
        (Some(_), None) => Err("--verifier is only for a lean-bunker --program-id".into()),
        (Some(_), Some(p)) if *p == DEFAULT_PROGRAM_ID => Err(format!(
            "--verifier is only for a lean-bunker --program-id; {DEFAULT_PROGRAM_ID} is the built-in (Rust) program, \
             which takes no verifier account"
        )),
        _ => Ok(()),
    }
}

/// The one place the lean-bunker verifier account is added: with a verifier, every instruction
/// to the bunker program goes through `with_verifier` (the verifier right after the bunker, SPEC
/// Appendix A); all others (stake, ComputeBudget, system) are untouched.
fn route(program_id: &Pubkey, verifier: Option<&Pubkey>, ixs: Vec<Instruction>) -> Vec<Instruction> {
    match verifier {
        None => ixs,
        Some(v) => ixs.into_iter().map(|ix| if ix.program_id == *program_id { with_verifier(ix, v) } else { ix }).collect(),
    }
}

impl Ctx {
    fn new(cli: &Cli) -> R<Ctx> {
        check_verifier_flag(cli.program_id.as_ref(), cli.verifier.as_ref())?;
        let url = cli
            .url
            .clone()
            .or_else(|| solana_config_value("json_rpc_url"))
            .unwrap_or_else(|| "http://localhost:8899".into());
        let kp_path = cli
            .keypair
            .clone()
            .or_else(|| solana_config_value("keypair_path").map(PathBuf::from))
            .unwrap_or_else(|| home().join(".config/solana/id.json"));
        let program_id = cli.program_id.unwrap_or(DEFAULT_PROGRAM_ID);
        let custom_program = program_id != DEFAULT_PROGRAM_ID;
        if custom_program {
            eprintln!(
                "WARNING: using program {program_id}, NOT the built-in {DEFAULT_PROGRAM_ID}. A malicious program with the \
                 same layout can pass every check; only continue if you deployed or audited it."
            );
        }
        Ok(Ctx {
            custom_program,
            custom_program_flag: cli.custom_program,
            trust_flag: cli.i_trust_this_bunker,
            rpc: RpcClient::new_with_commitment(url, CommitmentConfig::confirmed()),
            program_id,
            verifier: cli.verifier,
            payer: read_kp(&kp_path)?,
        })
    }

    fn account(&self, pk: &Pubkey) -> R<Option<Account>> {
        self.rpc
            .get_account_with_commitment(pk, CommitmentConfig::confirmed())
            .map(|r| r.value)
            .map_err(|e| format!("rpc: cannot read {pk}: {e}"))
    }
}

// ------------------------------------------------------------------ sending

fn explain_client_error(ctx: &Ctx, e: &ClientError, programs: &[Pubkey], sig: Option<&Signature>) -> String {
    match e.kind() {
        ErrorKind::RpcError(RpcError::RpcResponseError {
            data: RpcResponseErrorData::SendTransactionPreflightFailure(r), ..
        }) => match &r.err {
            Some(err) => explain(&TransactionError::from(err.clone()), r.logs.as_deref().unwrap_or(&[]), programs, &ctx.program_id),
            None => e.to_string(),
        },
        ErrorKind::TransactionError(te) => {
            let logs = sig.and_then(|s| fetch_logs(ctx, s)).unwrap_or_default();
            explain(te, &logs, programs, &ctx.program_id)
        }
        _ => e.to_string(),
    }
}

/// Logs of a landed transaction (best effort; also v1), see `errors::fetch_logs`.
fn fetch_logs(ctx: &Ctx, sig: &Signature) -> Option<Vec<String>> {
    stake_bunker_cli::errors::fetch_logs(&ctx.rpc, sig)
}

fn dedup<'a>(payer: &'a Keypair, extra: &[&'a Keypair]) -> Vec<&'a Keypair> {
    let mut all = vec![payer];
    for k in extra {
        if !all.iter().any(|a| a.pubkey() == k.pubkey()) {
            all.push(k);
        }
    }
    all
}

impl Ctx {
    fn route(&self, ixs: Vec<Instruction>) -> Vec<Instruction> {
        route(&self.program_id, self.verifier.as_ref(), ixs)
    }

    /// Legacy transaction; `cu` adds a ComputeBudget limit instruction first (None: no budget ix).
    fn send(&self, ixs: Vec<Instruction>, cu: Option<u32>, extra: &[&Keypair]) -> R<Signature> {
        let mut all = Vec::new();
        if let Some(cu) = cu {
            all.push(ComputeBudgetInstruction::set_compute_unit_limit(cu));
        }
        all.extend(self.route(ixs));
        let programs: Vec<Pubkey> = all.iter().map(|i| i.program_id).collect();
        let bh = self.rpc.get_latest_blockhash().map_err(|e| format!("rpc: {e}"))?;
        let signers = dedup(&self.payer, extra);
        let tx = Transaction::new_signed_with_payer(&all, Some(&self.payer.pubkey()), &signers, bh);
        let sig = tx.signatures[0];
        self.rpc
            .send_and_confirm_transaction(&tx)
            .map(|s| {
                eprintln!("tx: {s}");
                s
            })
            .map_err(|e| explain_client_error(self, &e, &programs, Some(&sig)))
    }

    /// One v1 transaction (limit 4096 bytes): compute-unit limit and loaded-accounts-data-size
    /// go in the v1 config, there is no ComputeBudget instruction.
    fn send_v1(&self, ixs: Vec<Instruction>, cu: u32, loaded: u32, extra: &[&Keypair]) -> R<Signature> {
        let ixs = self.route(ixs);
        let programs: Vec<Pubkey> = ixs.iter().map(|i| i.program_id).collect();
        let bh = self.rpc.get_latest_blockhash().map_err(|e| format!("rpc: {e}"))?;
        let msg = v1::Message::try_compile_with_config(
            &self.payer.pubkey(),
            &ixs,
            bh,
            v1::TransactionConfig::empty()
                .with_compute_unit_limit(cu)
                .with_loaded_accounts_data_size_limit(loaded),
        )
        .map_err(|e| format!("cannot build the v1 transaction: {e}"))?;
        let signers = dedup(&self.payer, extra);
        let tx = VersionedTransaction::try_new(VersionedMessage::V1(msg), &signers)
            .map_err(|e| format!("cannot sign the v1 transaction: {e}"))?;
        let sig = tx.signatures[0];
        self.rpc
            .send_and_confirm_transaction(&tx)
            .map(|s| {
                eprintln!("tx: {s}");
                s
            })
            .map_err(|e| explain_client_error(self, &e, &programs, Some(&sig)))
    }

    fn bunker_state(&self, bunker: &Pubkey, expected: &[[u8; PK_LEN]]) -> R<BunkerState> {
        let acct = self.account(bunker)?;
        verify_bunker(&self.program_id, bunker, acct.as_ref().map(|a| (&a.owner, a.data.as_slice())), expected)
    }

    /// Verified on chain AND trusted by `trust::classify`; the refusal says whether `--force` may
    /// override it (only "not a bunker at all").
    fn classify_bunker(&self, bunker: &Pubkey, expected: &[[u8; PK_LEN]]) -> Result<BunkerState, Refusal> {
        let read = self.account(bunker).map(|a| a.map(|a| (a.owner, a.data)));
        let t = Trust {
            payer: &self.payer.pubkey(),
            expected_keys_matched: false,
            trust_flag: self.trust_flag,
            custom_program: self.custom_program,
            custom_program_flag: self.custom_program_flag,
        };
        let (s, basis) = trust::classify_read(&self.program_id, bunker, read, expected, &t)?;
        match basis {
            Basis::ExpectedKeys => {}
            Basis::OwnBunker => eprintln!("note: {bunker} is a bunker you created ({} of {} keys)", s.threshold, s.key_count),
            Basis::Flag => eprintln!(
                "WARNING (--i-trust-this-bunker): trusting {bunker}, created by {}. Its keys:
{}",
                s.initializer,
                trust::key_lines(&s)
            ),
        }
        Ok(s)
    }

    /// A bunker we are willing to point a stake at (or approve a custodian move to).
    fn trusted_bunker(&self, bunker: &Pubkey, expected: &[[u8; PK_LEN]]) -> R<BunkerState> {
        self.classify_bunker(bunker, expected).map_err(|r| r.message().to_string())
    }

    fn clock(&self) -> R<stake_bunker_cli::stake_acct::Clock> {
        let a = self.account(&solana_sdk_ids::sysvar::clock::ID)?.ok_or("no clock sysvar")?;
        decode_clock(&a.data)
    }

    fn stake_meta(&self, stake: &Pubkey) -> R<StakeMeta> {
        let a = self.account(stake)?.ok_or_else(|| format!("stake account {stake} does not exist"))?;
        if a.owner != solana_sdk_ids::stake::ID {
            return Err(format!("{stake} is not a stake account (owner {})", a.owner));
        }
        decode_stake_meta(&a.data)
    }
}

// ------------------------------------------------------------------ commands

fn cmd_keygen(out: &Path) -> R<()> {
    let pub_path = PathBuf::from(format!("{}.pub", out.display()));
    if pub_path.exists() {
        return Err(format!("{} already exists; refusing to overwrite", pub_path.display()));
    }
    let k = FalconKey::generate();
    // create_new + mode 0600: atomic, never overwrites, secret not readable by other users
    k.save(out).map_err(|e| match e.kind() {
        std::io::ErrorKind::AlreadyExists => format!("{} already exists; refusing to overwrite a key", out.display()),
        _ => format!("write {}: {e}", out.display()),
    })?;
    write_new(&pub_path, &k.pk, false).map_err(|e| format!("write {}: {e}", pub_path.display()))?;
    println!("secret key: {} (keep it private and backed up)", out.display());
    println!("public key: {}", pub_path.display());
    println!("fingerprint: {}", fingerprint(&k.pk)?);
    Ok(())
}

fn cmd_init(ctx: &Ctx, threshold: u8, key_files: &[PathBuf]) -> R<()> {
    let keys = load_pubkeys(key_files)?;
    let n = keys.len();
    if n == 0 || n > 3 {
        return Err("a bunker holds 1 to 3 keys".into());
    }
    if threshold == 0 || threshold as usize > n {
        return Err(format!("threshold must be between 1 and {n}"));
    }
    for (i, a) in keys.iter().enumerate() {
        if keys[..i].contains(a) {
            return Err(format!("{} is the same key as an earlier --key", key_files[i].display()));
        }
    }
    let id = Keypair::new().pubkey().to_bytes();
    let me = ctx.payer.pubkey();
    let (bunker, _) = bunker_pda(&ctx.program_id, &me, &id);
    let json = PathBuf::from(format!("{bunker}.json"));
    let meta = serde_json::json!({
        "bunker": bunker.to_string(),
        "bunker_id": hex(&id),
        "initializer": me.to_string(),
        "program_id": ctx.program_id.to_string(),
        "threshold": threshold,
        "keys": keys.iter().map(|k| fingerprint(k)).collect::<R<Vec<_>>>()?,
    });
    std::fs::write(&json, serde_json::to_string_pretty(&meta).unwrap() + "\n")
        .map_err(|e| format!("write {}: {e}", json.display()))?;
    ctx.send(vec![ix_init(&ctx.program_id, &me, &me, &id, threshold, n as u8)], None, &[])?;
    for (i, k) in keys.iter().enumerate() {
        // AddKey's transaction is 1,103 bytes of the 1232 limit (measured on devnet, SPEC section 9)
        // and needs ~46k CU (under the default limit): no ComputeBudget ix. With --verifier
        // (lean-bunker) the verifier account adds 33 B, so 1,136 B here (payer = initializer); a
        // separate payer adds another 96 B (its key and signature) and reaches exactly 1232 B (SPEC Appendix A).
        ctx.send(vec![ix_add_key(&ctx.program_id, &me, &id, i as u8, k)], None, &[])?;
    }
    ctx.send(vec![ix_finalize(&ctx.program_id, &me, &id)], None, &[])?;
    let s = ctx.bunker_state(&bunker, &keys)?;
    println!("bunker address: {bunker}");
    println!("saved: {}", json.display());
    println!("threshold {} of {} keys, finalized", s.threshold, s.key_count);
    Ok(())
}

fn lamports(sol: f64) -> R<u64> {
    if !(sol.is_finite() && sol > 0.0) {
        return Err("--sol must be a positive number".into());
    }
    Ok((sol * 1e9).round() as u64)
}

fn cmd_create_stake(ctx: &Ctx, bunker: &Pubkey, sol: f64, vote: &Pubkey, withdrawer: &Path) -> R<()> {
    let w = read_kp(withdrawer)?;
    let lamports = lamports(sol)?;
    let stake = Keypair::new();
    let auth = Authorized { staker: w.pubkey(), withdrawer: w.pubkey() };
    let ixs = stake_ix::create_account_and_delegate_stake(
        &ctx.payer.pubkey(),
        &stake.pubkey(),
        vote,
        &auth,
        &Lockup::default(),
        lamports,
    );
    ctx.send(ixs, None, &[&stake, &w])?;
    println!("stake account: {}", stake.pubkey());
    println!("withdraw key: {} (keep it: without it the funds are stuck)", w.pubkey());
    println!("next: bunker lock-stake --bunker {bunker} --stake {} --withdrawer {}", stake.pubkey(), withdrawer.display());
    Ok(())
}

fn cmd_lock_stake(ctx: &Ctx, bunker: &Pubkey, stake: &Pubkey, withdrawer: &Path, expect: &[PathBuf]) -> R<()> {
    let expected = load_pubkeys(expect)?;
    // Nothing is sent to an unverified or untrusted bunker: structure, PDA derivation, and then
    // expected keys / our own bunker / --i-trust-this-bunker.
    ctx.trusted_bunker(bunker, &expected)?;
    let w = read_kp(withdrawer)?;
    let meta = ctx.stake_meta(stake)?;
    if meta.withdrawer != w.pubkey() {
        return Err(format!("{} is not the withdraw key of {stake} (that is {})", w.pubkey(), meta.withdrawer));
    }
    let clock = ctx.clock()?;
    if meta.lockup_in_force(&clock) {
        if meta.custodian == *bunker {
            println!("stake {stake} is already locked with bunker {bunker}; nothing to do");
            return Ok(());
        }
        return Err(format!(
            "stake account is already locked by custodian {} until {}",
            meta.custodian,
            meta.locked_until(&clock)
        ));
    }
    let args = LockupArgs { unix_timestamp: Some(i64::MAX), epoch: Some(u64::MAX), custodian: Some(*bunker) };
    ctx.send(vec![stake_ix::set_lockup(stake, &args, &w.pubkey())], None, &[&w])?;
    println!("stake {stake} is now locked with custodian {bunker}");
    println!("from now on a withdraw needs the quorum of Falcon keys AND the withdraw key {}", w.pubkey());
    Ok(())
}

/// The danger checks on a decoded action (same function for propose, approve and oneshot).
fn check_danger(ctx: &Ctx, bunker: &Pubkey, a: &Action, expected_custodian_keys: &[[u8; PK_LEN]], force: bool) -> R<()> {
    // A structurally valid bunker that fails the trust decision, or an account the RPC could not
    // read, is a HARD refusal: --force only overrides "the target is not a bunker at all"
    // (e.g. a plain wallet or another multisig).
    let hard = std::cell::RefCell::new(None::<String>);
    let check = |c: &Pubkey| match ctx.classify_bunker(c, expected_custodian_keys) {
        Ok(_) => Ok(()),
        Err(r) if r.overridable() => Err(r.message().to_string()),
        Err(r) => {
            let m = r.message().to_string();
            hard.borrow_mut().get_or_insert(m.clone());
            Err(m)
        }
    };
    let problems = actions::danger_problems(a, bunker, &check);
    if let Some(m) = hard.into_inner() {
        return Err(format!("refusing the new custodian: {m}"));
    }
    actions::enforce(problems, force)
}

fn build_action(st: &BunkerState, a: &ActionCmd) -> R<Action> {
    Ok(match a {
        ActionCmd::Withdraw { stake, to, lamports } => {
            Action::Withdraw { stake: stake.to_bytes(), recipient: to.to_bytes(), lamports: *lamports }
        }
        ActionCmd::AuthorizeWithdrawer { stake, new_withdrawer } => {
            Action::AuthorizeWithdrawer { stake: stake.to_bytes(), new_withdrawer: new_withdrawer.to_bytes() }
        }
        ActionCmd::Unlock { stake } => {
            Action::SetLockup { stake: stake.to_bytes(), unix_ts: Some(0), epoch: Some(0), custodian: None }
        }
        ActionCmd::MigrateCustodian { stake, new_custodian, .. } => {
            Action::SetLockup { stake: stake.to_bytes(), unix_ts: None, epoch: None, custodian: Some(new_custodian.to_bytes()) }
        }
        ActionCmd::ReplaceKey { index, new_key } => {
            if *index >= st.key_count {
                return Err(format!("key slot {index} is out of range (the bunker has {} keys)", st.key_count));
            }
            let raw = read_pubkey(new_key).map_err(|e| format!("{}: {e}", new_key.display()))?;
            stake_bunker_cli::state::prepare_key(&raw)?;
            Action::ReplaceKey { index: *index, raw_pk: raw }
        }
        ActionCmd::SetThreshold { threshold } => {
            if *threshold == 0 || *threshold > st.key_count {
                return Err(format!("threshold must be between 1 and {}", st.key_count));
            }
            Action::SetThreshold { threshold: *threshold }
        }
    })
}

/// Shows what is about to be signed (decoded action, hash recomputed from its bytes, quorum
/// status) and asks y/N. `yes` skips the question (not the display).
fn review_and_confirm(action: Option<&Action>, hash: &[u8; 32], quorum: &str, threshold_now: u8, yes: bool) -> R<()> {
    use std::io::IsTerminal;
    println!("---- about to sign ----");
    match action {
        Some(a) => {
            let bytes = pending::encode(a);
            println!("action: {}", actions::describe_at(a, Some(threshold_now)));
            println!("action hash (recomputed from the action bytes): {}", hex(&action_hash(&bytes)));
        }
        None => println!("action: UNKNOWN (--blind); hash {}", hex(hash)),
    }
    println!("quorum: {quorum}");
    println!("-----------------------");
    if yes {
        return Ok(());
    }
    trust::require_tty_or_yes(false, std::io::stdin().is_terminal())?;
    let stdin = std::io::stdin();
    if trust::ask(&mut stdin.lock(), &mut std::io::stderr(), "Sign this?")? {
        Ok(())
    } else {
        Err("not confirmed; nothing signed".into())
    }
}

fn key_slot(st: &BunkerState, k: &FalconKey, bunker: &Pubkey) -> R<u8> {
    match st.key_index_of(&k.pk)? {
        Some(i) => Ok(i as u8),
        None => Err(format!("Falcon key {} is not one of bunker {bunker}'s keys", fingerprint(&k.pk).unwrap_or_default())),
    }
}

fn pending_path(bunker: &Pubkey, over: &Option<PathBuf>) -> PathBuf {
    over.clone().unwrap_or_else(|| pending::path_for(&bunker.to_string()))
}

#[allow(clippy::too_many_arguments)]
fn cmd_propose(ctx: &Ctx, bunker: &Pubkey, key: &Path, file_only: bool, force: bool, yes: bool, over: &Option<PathBuf>, a: &ActionCmd) -> R<()> {
    let expected_custodian = match a {
        ActionCmd::MigrateCustodian { expect_key, .. } => load_pubkeys(expect_key)?,
        _ => vec![],
    };
    let st = ctx.bunker_state(bunker, &[])?;
    let k = load_falcon(key)?;
    let idx = key_slot(&st, &k, bunker)?;
    let action = build_action(&st, a)?;
    check_danger(ctx, bunker, &action, &expected_custodian, force)?;
    let bytes = pending::encode(&action);
    let hash = action_hash(&bytes);
    let path = pending_path(bunker, over);
    println!("action: {}", actions::describe_at(&action, Some(st.threshold)));
    println!("action hash: {}", hex(&hash));
    if !file_only && st.replaces_approved_proposal(&hash) {
        // Replacing a proposal that already reached the threshold does NOT cancel it.
        eprintln!(
            "WARNING: the pending proposal {} already has {} of {} approvals. Proposing this REPLACES it on chain but \
             does NOT cancel it: its signatures are public (in its Propose / Approve transactions) and stay valid \
             until the next execution, so anyone can still execute it with them (a one-shot) until then. To \
             invalidate it, execute something with the quorum, for example a no-op `set-threshold --threshold {}` \
             (the current threshold).",
            hex(&st.pending_hash),
            st.approval_count(),
            st.threshold,
            st.threshold
        );
        if !yes {
            trust::require_tty_or_yes(false, stdin_is_tty())?;
            let stdin = std::io::stdin();
            if !trust::ask(&mut stdin.lock(), &mut std::io::stderr(), "Replace it anyway?")? {
                return Err("not confirmed; nothing signed or sent".into());
            }
        }
    }
    let msg = approval_message(ctx.program_id.as_array(), bunker.as_array(), st.nonce, &hash);
    let sig = k.sign(&msg);
    let mut p = Pending::new(&bunker.to_string(), &ctx.program_id.to_string(), &action, st.nonce);
    p.add_sig(idx, &sig);
    if file_only {
        p.save(&path)?;
        println!("wrote {} with key {idx}'s signature (nonce {}); no transaction sent", path.display(), st.nonce);
        println!("next: other holders run `bunker sign` on this file, then `bunker execute --oneshot`");
        return Ok(());
    }
    if st.pending && st.pending_hash == hash {
        eprintln!("note: this proposal is already pending; your signature adds key {idx}'s approval");
    } else if st.pending {
        eprintln!("note: this replaces the pending proposal {}", hex(&st.pending_hash));
    }
    ctx.send(vec![ix_propose(&ctx.program_id, bunker, &hash, idx, &sig)], Some(CU_SINGLE), &[])?;
    p.save(&path)?;
    println!("proposed by key {idx} (threshold {} of {})", st.threshold, st.key_count);
    println!("wrote {}; give it to the other key holders (`approve`, or `sign` for a one-shot)", path.display());
    println!("note: signatures stay valid until the next execution moves the bunker nonce (now {})", st.nonce);
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn cmd_approve(ctx: &Ctx, bunker: &Pubkey, key: &Path, over: &Option<PathBuf>, blind: bool, yes: bool, force: bool, expect: &[PathBuf]) -> R<()> {
    let expected = load_pubkeys(expect)?;
    let st = ctx.bunker_state(bunker, &[])?;
    if !st.pending {
        return Err("no proposal is pending on this bunker".into());
    }
    let k = load_falcon(key)?;
    let idx = key_slot(&st, &k, bunker)?;
    if st.approvals & (1 << idx) != 0 {
        return Err(format!("key {idx} already approved this proposal"));
    }
    let path = pending_path(bunker, over);
    let file = Pending::load(&path).ok();
    let shown = match file.as_ref().map(|p| p.action().map(|a| (p.hash(), a))) {
        Some(Ok((Ok(h), a))) if h == st.pending_hash => Some(a),
        _ if blind => {
            eprintln!("warning (--blind): approving hash {} without seeing the action", hex(&st.pending_hash));
            None
        }
        _ => {
            return Err(format!(
                "no pending file {} matches the on-chain proposal {}; you would be approving something you cannot see. \
                 Get the proposer's file, or pass --blind",
                path.display(),
                hex(&st.pending_hash)
            ))
        }
    };
    if let Some(a) = &shown {
        // the proposer's machine checked this once; we check again on the bytes we are about to sign
        check_danger(ctx, bunker, a, &expected, force)?;
    }
    let quorum = format!("{} of {} approvals so far; yours would make {}", st.approval_count(), st.threshold, st.approval_count() + 1);
    review_and_confirm(shown.as_ref(), &st.pending_hash, &quorum, st.threshold, yes)?;
    let msg = approval_message(ctx.program_id.as_array(), bunker.as_array(), st.nonce, &st.pending_hash);
    let sig = k.sign(&msg);
    ctx.send(vec![ix_approve(&ctx.program_id, bunker, idx, &sig)], Some(CU_SINGLE), &[])?;
    println!("approved by key {idx} ({} of {} approvals)", st.approval_count() + 1, st.threshold);
    // keep the signature in the file too (it is also valid for a one-shot at this nonce)
    if let (Some(mut p), true) = (file, shown.is_some()) {
        if p.nonce == st.nonce {
            p.add_sig(idx, &sig);
            p.save(&path)?;
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn cmd_sign(ctx: &Ctx, bunker: &Pubkey, key: &Path, over: &Option<PathBuf>, yes: bool, force: bool, expect: &[PathBuf]) -> R<()> {
    let expected = load_pubkeys(expect)?;
    let st = ctx.bunker_state(bunker, &[])?;
    let path = pending_path(bunker, over);
    let mut p = Pending::load(&path)?;
    if p.bunker != bunker.to_string() || p.program_id != ctx.program_id.to_string() {
        return Err(format!("{} is for bunker {} (program {}), not {bunker}", path.display(), p.bunker, p.program_id));
    }
    if p.nonce != st.nonce {
        return Err(format!(
            "{} was made at nonce {}, but the bunker is now at nonce {} (something was executed since): \
             its signatures can no longer execute. Start over with `propose --file-only`",
            path.display(),
            p.nonce,
            st.nonce
        ));
    }
    let action = p.action()?;
    let hash = p.hash()?;
    let k = load_falcon(key)?;
    let idx = key_slot(&st, &k, bunker)?;
    // the proposer's machine checked this once; we check again on the bytes we are about to sign
    check_danger(ctx, bunker, &action, &expected, force)?;
    // count only the collected signatures that verify for this bunker, nonce and action
    let msg = approval_message(ctx.program_id.as_array(), bunker.as_array(), st.nonce, &hash);
    let valid = |i: u8, sig: &[u8; 666]| {
        st.has_key(i as usize) && stake_bunker_cli::state::verify_prepared(&st.keys[i as usize], &msg, sig)
    };
    let (good, bad) = pending::split_verified(&p.collected()?, Some(idx), valid);
    let slots = |v: &[u8]| v.iter().map(|i| i.to_string()).collect::<Vec<_>>().join(", ");
    if !bad.is_empty() {
        eprintln!(
            "WARNING: the collected signature(s) of key(s) [{}] in {} do NOT verify for this bunker, nonce and action; \
             they are not counted, and `execute --oneshot` will refuse this file until those holders run `bunker sign` again",
            slots(&bad),
            path.display()
        );
    }
    let quorum = format!(
        "{} other valid signature(s) collected (keys [{}]); with yours {} of the {} needed for a one-shot. Nothing is sent now",
        good.len(),
        slots(&good),
        good.len() + 1,
        st.threshold
    );
    review_and_confirm(Some(&action), &hash, &quorum, st.threshold, yes)?;
    p.add_sig(idx, &k.sign(&msg));
    p.save(&path)?;
    let have = good.len() + 1;
    println!("signed by key {idx}; {have} of {} valid signatures collected in {}", st.threshold, path.display());
    if have >= st.threshold as usize && bad.is_empty() {
        println!("next: bunker execute --bunker {bunker} --oneshot   (anyone with a fee payer, plus the withdraw key if the action needs it)");
    } else if have >= st.threshold as usize {
        println!("enough valid signatures, but remove or re-sign the invalid entries above before `execute --oneshot`");
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn cmd_execute(ctx: &Ctx, bunker: &Pubkey, withdrawer: &Option<PathBuf>, oneshot: bool, keys: &[PathBuf], over: &Option<PathBuf>, loaded: Option<u32>, yes: bool, force: bool, expect: &[PathBuf]) -> R<()> {
    let expected = load_pubkeys(expect)?;
    let st = ctx.bunker_state(bunker, &[])?;
    let path = pending_path(bunker, over);
    let p = Pending::load(&path)?;
    if p.bunker != bunker.to_string() || p.program_id != ctx.program_id.to_string() {
        return Err(format!("{} is for bunker {} (program {}), not {bunker}", path.display(), p.bunker, p.program_id));
    }
    let action = p.action()?;
    let hash = p.hash()?;
    println!("action: {}", actions::describe_at(&action, Some(st.threshold)));
    // signatures collected in the file are only usable at the nonce they were made at
    let collected = if !oneshot || p.sigs.is_empty() {
        vec![]
    } else if p.nonce == st.nonce {
        p.collected()?
    } else {
        eprintln!(
            "warning: the {} signature(s) in {} were made at nonce {}, the bunker is at {}: ignoring them",
            p.sigs.len(),
            path.display(),
            p.nonce,
            st.nonce
        );
        vec![]
    };
    if oneshot {
        // same danger checks as propose, then show + confirm before anything is signed or sent
        check_danger(ctx, bunker, &action, &expected, force)?;
        let slots: Vec<String> = collected.iter().map(|(i, _)| i.to_string()).collect();
        let quorum = format!(
            "executes IMMEDIATELY (threshold {} of {}) with collected signatures from keys [{}] plus your {} --key file(s)",
            st.threshold,
            st.key_count,
            slots.join(", "),
            keys.len()
        );
        review_and_confirm(Some(&action), &hash, &quorum, st.threshold, yes)?;
    }

    let w = match withdrawer {
        Some(f) => Some(read_kp(f)?),
        None => None,
    };
    let w_ref: &Keypair = w.as_ref().unwrap_or(&ctx.payer);
    if let Some(stake) = actions::withdraw_authority_stake(&action) {
        let meta = ctx.stake_meta(&stake)?;
        if meta.withdrawer != w_ref.pubkey() {
            return Err(format!(
                "{} is not the withdraw key of {stake} (that is {}). This action needs the quorum AND the withdraw key; \
                 pass it with --withdrawer. If the withdraw key is lost, the funds are stuck",
                w_ref.pubkey(),
                meta.withdrawer
            ));
        }
    }
    let extra = actions::execute_accounts(&action, &w_ref.pubkey());

    if oneshot {
        let need = st.threshold as usize;
        let msg = approval_message(ctx.program_id.as_array(), bunker.as_array(), st.nonce, &hash);
        let covered = |i: u8| collected.iter().any(|(j, _)| *j == i);
        let mut local = Vec::new();
        for f in keys {
            if collected.len() + local.len() >= need {
                break;
            }
            let k = load_falcon(f)?;
            let i = key_slot(&st, &k, bunker)?;
            if covered(i) || local.iter().any(|(j, _)| *j == i) {
                eprintln!("note: key slot {i} ({}) already has a signature; skipping", f.display());
                continue;
            }
            local.push((i, k.sign(&msg)));
        }
        let valid = |i: u8, sig: &[u8; 666]| {
            st.has_key(i as usize) && stake_bunker_cli::state::verify_prepared(&st.keys[i as usize], &msg, sig)
        };
        let sigs = pending::gather(need, valid, &collected, &local)?;
        let cu = cu_oneshot(sigs.len());
        let ix = ix_execute_with_sigs(&ctx.program_id, bunker, &action, &sigs, &extra);
        ctx.send_v1(vec![ix], cu, loaded.unwrap_or(V1_LOADED_ACCOUNTS_DATA_SIZE), &[w_ref])?;
    } else {
        if !st.pending {
            return Err("no proposal is pending on this bunker (use `propose` first, or `--oneshot`)".into());
        }
        if st.pending_hash != hash {
            return Err(format!(
                "pending file {} (hash {}) does not match the on-chain proposal ({})",
                path.display(),
                hex(&hash),
                hex(&st.pending_hash)
            ));
        }
        if st.approval_count() < st.threshold as u32 {
            return Err(format!(
                "InsufficientApprovals: {} of {} approvals so far; run `approve` with more keys",
                st.approval_count(),
                st.threshold
            ));
        }
        ctx.send(vec![ix_execute(&ctx.program_id, bunker, &action, &extra)], Some(CU_SINGLE), &[w_ref])?;
    }
    let _ = std::fs::remove_file(&path);
    println!("executed");
    Ok(())
}

fn cmd_status(ctx: &Ctx, bunker: &Pubkey, over: &Option<PathBuf>) -> R<()> {
    let acct = ctx.account(bunker)?;
    let s = verify_bunker(&ctx.program_id, bunker, acct.as_ref().map(|a| (&a.owner, a.data.as_slice())), &[])?;
    println!("bunker: {bunker}");
    println!("program: {}", ctx.program_id);
    println!("initializer: {}", s.initializer);
    println!("threshold: {} of {} keys", s.threshold, s.key_count);
    for i in 0..s.key_count as usize {
        println!("  key {i}: {}", fingerprint_prepared(&s.keys[i]));
    }
    println!("nonce: {}", s.nonce);
    if !s.pending {
        println!("pending: none");
    } else {
        let hash = hex(&s.pending_hash);
        let shown = Pending::load(&pending_path(bunker, over))
            .ok()
            .filter(|p| p.hash().map(|h| h == s.pending_hash).unwrap_or(false))
            .and_then(|p| p.action().ok());
        match shown {
            Some(a) => println!("pending: {} (hash {hash})", actions::describe_at(&a, Some(s.threshold))),
            None => println!("pending: hash {hash} (no matching pending file, action unknown)"),
        }
        let who: Vec<String> = (0..3).filter(|i| s.approvals & (1 << i) != 0).map(|i| i.to_string()).collect();
        println!("approvals: {} of {} (keys {})", s.approval_count(), s.threshold, who.join(", "));
    }
    println!();
    println!("{NOTES}");
    Ok(())
}

fn stdin_is_tty() -> bool {
    use std::io::IsTerminal;
    std::io::stdin().is_terminal()
}

fn run(cli: Cli) -> R<()> {
    match &cli.cmd {
        Cmd::Keygen { out } => cmd_keygen(out),
        Cmd::Init { threshold, key } => cmd_init(&Ctx::new(&cli)?, *threshold, key),
        Cmd::CreateStake { bunker, sol, vote, withdrawer } => cmd_create_stake(&Ctx::new(&cli)?, bunker, *sol, vote, withdrawer),
        Cmd::LockStake { bunker, stake, withdrawer, expect_key } => cmd_lock_stake(&Ctx::new(&cli)?, bunker, stake, withdrawer, expect_key),
        Cmd::Propose { bunker, key, file_only, force, yes, pending, action } => {
            cmd_propose(&Ctx::new(&cli)?, bunker, key, *file_only, *force, *yes, pending, action)
        }
        Cmd::Approve { bunker, key, pending, blind, yes, force, expect_key } => {
            trust::require_tty_or_yes(*yes, stdin_is_tty())?;
            cmd_approve(&Ctx::new(&cli)?, bunker, key, pending, *blind, *yes, *force, expect_key)
        }
        Cmd::Sign { bunker, key, pending, yes, force, expect_key } => {
            trust::require_tty_or_yes(*yes, stdin_is_tty())?;
            cmd_sign(&Ctx::new(&cli)?, bunker, key, pending, *yes, *force, expect_key)
        }
        Cmd::Execute { bunker, withdrawer, oneshot, key, pending, loaded_accounts_data_size, yes, force, expect_key } => {
            if *oneshot {
                trust::require_tty_or_yes(*yes, stdin_is_tty())?;
            }
            cmd_execute(&Ctx::new(&cli)?, bunker, withdrawer, *oneshot, key, pending, *loaded_accounts_data_size, *yes, *force, expect_key)
        }
        Cmd::Status { bunker, pending } => cmd_status(&Ctx::new(&cli)?, bunker, pending),
    }
}

fn main() {
    if let Err(e) = run(Cli::parse()) {
        eprintln!("error: {e}");
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use solana_instruction::AccountMeta;
    use stake_bunker_cli::tx::LEAN_VERIFIER_ID;

    #[test]
    fn verifier_flag_needs_a_lean_program_id() {
        let lean = Pubkey::new_unique();
        let v = LEAN_VERIFIER_ID;
        assert!(check_verifier_flag(None, Some(&v)).is_err());
        let e = check_verifier_flag(Some(&DEFAULT_PROGRAM_ID), Some(&v)).unwrap_err();
        assert!(e.contains("built-in"), "{e}");
        assert!(check_verifier_flag(Some(&lean), Some(&v)).is_ok());
        assert!(check_verifier_flag(None, None).is_ok());
        assert!(check_verifier_flag(Some(&DEFAULT_PROGRAM_ID), None).is_ok());
    }

    #[test]
    fn route_adds_the_verifier_only_to_bunker_instructions() {
        let p = Pubkey::new_unique();
        let v = LEAN_VERIFIER_ID;
        let init = Pubkey::new_unique();
        let id = [7u8; 32];
        let bunker = bunker_pda(&p, &init, &id).0;
        let stake = Pubkey::new_unique();
        let w = Pubkey::new_unique();
        let sig = [0u8; 666];
        let act = Action::SetThreshold { threshold: 2 };
        let lockup = LockupArgs { unix_timestamp: None, epoch: None, custodian: Some(bunker) };
        let budget = ComputeBudgetInstruction::set_compute_unit_limit(300_000);
        let stake_ix = stake_ix::set_lockup(&stake, &lockup, &w);
        let ixs = vec![
            budget.clone(),
            ix_init(&p, &init, &init, &id, 2, 3),
            ix_add_key(&p, &init, &id, 0, &[9u8; 897]),
            ix_finalize(&p, &init, &id),
            ix_propose(&p, &bunker, &[1u8; 32], 0, &sig),
            ix_approve(&p, &bunker, 1, &sig),
            ix_execute(&p, &bunker, &act, &[]),
            ix_execute_with_sigs(&p, &bunker, &act, &[(0, sig), (1, sig)], &[AccountMeta::new(stake, false)]),
            stake_ix.clone(),
        ];
        // without a verifier nothing changes
        assert_eq!(route(&p, None, ixs.clone()), ixs);
        let out = route(&p, Some(&v), ixs.clone());
        assert_eq!(out.len(), ixs.len());
        // ComputeBudget and stake instructions are untouched, and so are the bunker
        // instructions that take no verifier (InitBunker, Finalize)
        for i in [0, 1, 3, 8] {
            assert_eq!(out[i], ixs[i], "instruction {i} changed");
        }
        let verifier = AccountMeta::new_readonly(v, false);
        // AddKey: initializer, bunker, verifier
        assert_eq!(out[2].accounts.len(), 3);
        assert_eq!(out[2].accounts[..2], ixs[2].accounts[..]);
        assert_eq!(out[2].accounts[2], verifier);
        // Propose, Approve, Execute, ExecuteWithSigs: bunker, verifier, then the rest
        for i in 4..8 {
            assert_eq!(out[i].accounts.len(), ixs[i].accounts.len() + 1, "instruction {i}");
            assert_eq!(out[i].accounts[0], ixs[i].accounts[0], "instruction {i}");
            assert_eq!(out[i].accounts[1], verifier, "instruction {i}");
            assert_eq!(out[i].accounts[2..], ixs[i].accounts[1..], "instruction {i}");
            assert_eq!(out[i].data, ixs[i].data, "instruction {i}");
        }
        // an instruction to the same tags but another program is not the bunker's
        let other = Pubkey::new_unique();
        let foreign = ix_approve(&other, &bunker, 0, &sig);
        assert_eq!(route(&p, Some(&v), vec![foreign.clone()]), vec![foreign]);
    }
}
