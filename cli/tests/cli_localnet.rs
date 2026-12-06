//! End-to-end tests of the `bunker` binary against a real `solana-test-validator` with the
//! program deployed. They need the validator and the built program, so they are `#[ignore]`d:
//!
//!   cargo build-sbf --manifest-path program/Cargo.toml
//!   cargo test -p stake-bunker-cli -- --ignored --test-threads=1
//!
//! (on Windows, prefix both with `scripts/w` to run them in WSL)
//!
//! Each test starts its own validator (own ports and ledger) and kills it when done.

use solana_keypair::{write_keypair_file, Keypair};
use solana_pubkey::Pubkey;
use solana_signer::Signer;
use std::{
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    sync::atomic::{AtomicU16, Ordering},
    time::{Duration, Instant},
};

const PROGRAM_ID: Pubkey = Pubkey::new_from_array([7; 32]);
const BUNKER: &str = env!("CARGO_BIN_EXE_bunker");
static NEXT: AtomicU16 = AtomicU16::new(0);

struct Net {
    child: Child,
    dir: PathBuf,
    url: String,
    payer: PathBuf,
    vote: String,
}

impl Drop for Net {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// The program built by `cargo build-sbf --manifest-path program/Cargo.toml`: in
/// `$CARGO_TARGET_DIR/deploy`, else `<repo>/target/deploy` (where the program tests look too).
fn so_path() -> PathBuf {
    let target = std::env::var("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|_| Path::new(env!("CARGO_MANIFEST_DIR")).join("../target"));
    let so = target.join("deploy").join("stake_bunker_program.so");
    assert!(
        so.exists(),
        "program binary not found at {}; build it first, from the repository root, with: \
         cargo build-sbf --manifest-path program/Cargo.toml",
        so.display()
    );
    so
}

fn out(c: &mut Command) -> (bool, String, String) {
    let o = c.output().expect("spawn");
    (
        o.status.success(),
        String::from_utf8_lossy(&o.stdout).into_owned(),
        String::from_utf8_lossy(&o.stderr).into_owned(),
    )
}

impl Net {
    fn start(tag: &str) -> Net {
        let n = NEXT.fetch_add(1, Ordering::SeqCst);
        let base = 18000 + (std::process::id() as u16 % 40) * 100 + n * 50;
        let dir = std::env::temp_dir().join(format!("bunker-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let payer_kp = Keypair::new();
        let payer = dir.join("payer.keypair.json");
        write_keypair_file(&payer_kp, &payer).unwrap();
        let log = std::fs::File::create(dir.join("validator.log")).unwrap();
        let child = Command::new("solana-test-validator")
            .args(["--reset", "--ledger"])
            .arg(dir.join("ledger"))
            .args(["--rpc-port", &base.to_string()])
            .args(["--faucet-port", &(base + 1).to_string()])
            .args(["--gossip-port", &(base + 2).to_string()])
            .args(["--dynamic-port-range", &format!("{}-{}", base + 10, base + 45)])
            .args(["--slots-per-epoch", "32", "--mint", &payer_kp.pubkey().to_string()])
            .args(["--bpf-program", &PROGRAM_ID.to_string()])
            .arg(so_path())
            .stdout(Stdio::from(log.try_clone().unwrap()))
            .stderr(Stdio::from(log))
            .spawn()
            .expect("start solana-test-validator");
        let url = format!("http://127.0.0.1:{base}");
        let mut net = Net { child, dir, url, payer, vote: String::new() };
        let t = Instant::now();
        loop {
            let (ok, o, _) = out(Command::new("solana").args(["-u", &net.url, "--keypair"]).arg(&net.payer).arg("slot"));
            if ok && o.trim().parse::<u64>().map(|s| s > 5).unwrap_or(false) {
                break;
            }
            assert!(t.elapsed() < Duration::from_secs(120), "validator did not start; see {}", net.dir.display());
            std::thread::sleep(Duration::from_millis(500));
        }
        let (_, v, _) = out(Command::new("solana-keygen").arg("pubkey").arg(net.dir.join("ledger/vote-account-keypair.json")));
        net.vote = v.trim().to_string();
        net
    }

    /// Runs `bunker` as the payer, acknowledging that the test program is not the built-in id.
    fn bunker(&self, args: &[&str]) -> (bool, String, String) {
        self.bunker_with(&self.payer.to_string_lossy(), true, args)
    }

    fn bunker_with(&self, keypair: &str, custom_program_flag: bool, args: &[&str]) -> (bool, String, String) {
        let mut c = Command::new(BUNKER);
        c.current_dir(&self.dir)
            .args(["--url", &self.url, "--program-id", &PROGRAM_ID.to_string(), "--keypair", keypair]);
        if custom_program_flag {
            c.arg("--custom-program");
        }
        let r = out(c.args(args));
        println!("$ bunker {}\n{}{}", args.join(" "), r.1, r.2);
        r
    }

    fn ok(&self, args: &[&str]) -> String {
        let r = self.bunker(args);
        assert!(r.0, "bunker {args:?} failed:\n{}", r.2);
        r.1
    }

    fn solana(&self, args: &[&str]) -> String {
        let r = out(Command::new("solana").args(["-u", &self.url, "--keypair"]).arg(&self.payer).args(args));
        println!("$ solana {}\n{}{}", args.join(" "), r.1, r.2);
        assert!(r.0, "solana {args:?} failed:\n{}", r.2);
        r.1
    }

    fn balance(&self, pk: &str) -> u64 {
        let o = self.solana(&["balance", pk, "--lamports"]);
        o.split_whitespace().next().unwrap().parse().unwrap()
    }

    fn epoch(&self) -> u64 {
        self.solana(&["epoch"]).trim().parse().unwrap()
    }

    fn wait_epoch(&self, e: u64) {
        let t = Instant::now();
        while self.epoch() < e {
            assert!(t.elapsed() < Duration::from_secs(180), "epoch {e} never came");
            std::thread::sleep(Duration::from_secs(1));
        }
    }

    fn path(&self, name: &str) -> String {
        self.dir.join(name).to_string_lossy().into_owned()
    }

    fn keygen(&self, name: &str) -> String {
        let p = self.path(name);
        self.ok(&["keygen", "--out", &p]);
        p
    }

    /// `bunker init` with `n` fresh keys; returns (bunker address, key files, pubkey files).
    fn init(&self, threshold: &str, n: usize) -> (String, Vec<String>, Vec<String>) {
        self.init_as(&self.payer.to_string_lossy(), threshold, n)
    }

    fn init_as(&self, keypair: &str, threshold: &str, n: usize) -> (String, Vec<String>, Vec<String>) {
        let keys: Vec<String> = (0..n).map(|i| self.keygen(&format!("k{i}-{}.falcon", NEXT.fetch_add(1, Ordering::SeqCst)))).collect();
        let pubs: Vec<String> = keys.iter().map(|k| format!("{k}.pub")).collect();
        let mut args = vec!["init", "--threshold", threshold];
        for p in &pubs {
            args.push("--key");
            args.push(p);
        }
        let r = self.bunker_with(keypair, true, &args);
        assert!(r.0, "init failed: {}", r.2);
        let o = r.1;
        let addr = o.lines().find_map(|l| l.strip_prefix("bunker address: ")).expect("address line").trim().to_string();
        (addr, keys, pubs)
    }

    fn withdrawer(&self, name: &str) -> (String, String) {
        let kp = Keypair::new();
        let p = self.path(name);
        write_keypair_file(&kp, &p).unwrap();
        (p, kp.pubkey().to_string())
    }
}

fn stake_addr(create_out: &str) -> String {
    create_out.lines().find_map(|l| l.strip_prefix("stake account: ")).expect("stake line").trim().to_string()
}

#[test]
#[ignore]
fn full_flow_localnet() {
    let net = Net::start("flow");
    let (bunker, keys, pubs) = net.init("2", 3);

    let status = net.ok(&["status", "--bunker", &bunker]);
    assert!(status.contains("threshold: 2"), "{status}");
    assert!(status.contains("stays valid until the next execution"), "{status}");
    assert!(status.contains("withdraw key") && status.contains("stuck"), "{status}");

    // the stake: created with no lockup, delegated, then handed to the bunker with lock-stake
    let (w_file, w_pk) = net.withdrawer("withdrawer.keypair.json");
    net.solana(&["transfer", &w_pk, "1", "--allow-unfunded-recipient"]);
    let o = net.ok(&["create-stake", "--bunker", &bunker, "--sol", "3", "--vote", &net.vote, "--withdrawer", &w_file]);
    let stake = stake_addr(&o);

    // a bunker whose keys differ from what the user expects is refused
    let stranger = net.keygen("stranger.falcon");
    let wrong = format!("{stranger}.pub");
    let r = net.bunker(&["lock-stake", "--bunker", &bunker, "--stake", &stake, "--withdrawer", &w_file, "--expect-key", &wrong, "--expect-key", &pubs[1], "--expect-key", &pubs[2]]);
    assert!(!r.0 && r.2.contains("do not match"), "{}", r.2);
    // and the right keys (any order) are accepted
    net.ok(&["lock-stake", "--bunker", &bunker, "--stake", &stake, "--withdrawer", &w_file, "--expect-key", &pubs[2], "--expect-key", &pubs[0], "--expect-key", &pubs[1]]);
    let o = net.solana(&["stake-account", &stake]);
    assert!(o.contains(&format!("Custodian: {bunker}")), "{o}");

    // activate, deactivate (plain solana CLI), cool down
    let e = net.epoch();
    net.wait_epoch(e + 2);
    net.solana(&["deactivate-stake", &stake, "--stake-authority", &w_file]);
    let e = net.epoch();
    net.wait_epoch(e + 2);

    // propose -> approve -> execute
    let to = Keypair::new().pubkey().to_string();
    let sol = 1_000_000_000u64;
    net.ok(&["propose", "--bunker", &bunker, "--key", &keys[0], "withdraw", "--stake", &stake, "--to", &to, "--lamports", &sol.to_string()]);
    assert!(Path::new(&net.path(&format!("{bunker}.pending.json"))).exists());
    let st = net.ok(&["status", "--bunker", &bunker]);
    assert!(st.contains("Withdraw") && st.contains("approvals: 1 of 2"), "{st}");
    // not enough approvals yet
    let r = net.bunker(&["execute", "--bunker", &bunker, "--withdrawer", &w_file]);
    assert!(!r.0 && (r.2.contains("InsufficientApprovals") || r.2.contains("approvals")), "{}", r.2);
    net.ok(&["approve", "--bunker", &bunker, "--key", &keys[2], "--yes"]);
    net.ok(&["execute", "--bunker", &bunker, "--withdrawer", &w_file]);
    assert_eq!(net.balance(&to), sol);

    // the same again in one v1 transaction with two local signatures
    net.ok(&["propose", "--bunker", &bunker, "--key", &keys[0], "--file-only", "withdraw", "--stake", &stake, "--to", &to, "--lamports", &sol.to_string()]);
    net.ok(&["execute", "--bunker", &bunker, "--withdrawer", &w_file, "--oneshot", "--key", &keys[1], "--key", &keys[2], "--yes"]);
    assert_eq!(net.balance(&to), 2 * sol);
    let st = net.ok(&["status", "--bunker", &bunker]);
    assert!(st.contains("pending: none"), "{st}");

    // multi-device one-shot: k0 writes the file with its signature, k1 adds its own with `sign`
    // (each device holds only its own key), then anyone executes with NO secret key files
    let half = sol / 2;
    net.ok(&["propose", "--bunker", &bunker, "--key", &keys[0], "--file-only", "withdraw", "--stake", &stake, "--to", &to, "--lamports", &half.to_string()]);
    let o = net.ok(&["sign", "--bunker", &bunker, "--key", &keys[1], "--yes"]);
    assert!(o.contains("2 of 2 valid signatures collected"), "{o}");
    // a single (hostile) key holder proposing something else in between does not stop it
    let hostile = net.path("hostile.pending.json");
    net.ok(&["propose", "--bunker", &bunker, "--key", &keys[2], "--pending", &hostile, "withdraw", "--stake", &stake, "--to", &Keypair::new().pubkey().to_string(), "--lamports", "1"]);
    net.ok(&["execute", "--bunker", &bunker, "--withdrawer", &w_file, "--oneshot", "--yes"]);
    assert_eq!(net.balance(&to), 2 * sol + half);
    let st = net.ok(&["status", "--bunker", &bunker]);
    assert!(st.contains("pending: none"), "{st}");
    // the hostile proposal's signature died with that execution: it can no longer be signed onto
    let r = net.bunker(&["sign", "--bunker", &bunker, "--key", &keys[0], "--pending", &hostile, "--yes"]);
    assert!(!r.0 && r.2.contains("can no longer execute"), "{}", r.2);

    // Replacing a proposal that already has threshold approvals does not cancel it. The CLI
    // refuses without --yes (stdin is not a terminal here) and warns loudly with it; the replaced
    // proposal's signatures (keys 0 and 1, collected in its pending file) still execute it.
    net.ok(&["propose", "--bunker", &bunker, "--key", &keys[0], "withdraw", "--stake", &stake, "--to", &to, "--lamports", "1000"]);
    net.ok(&["approve", "--bunker", &bunker, "--key", &keys[1], "--yes"]);
    let other = net.path("other.pending.json");
    let r = net.bunker(&["propose", "--bunker", &bunker, "--key", &keys[2], "--pending", &other, "set-threshold", "--threshold", "2"]);
    assert!(!r.0 && r.2.contains("does NOT cancel it") && r.2.contains("--yes"), "{}", r.2);
    let st = net.ok(&["status", "--bunker", &bunker]);
    assert!(st.contains("approvals: 2 of 2"), "refused propose must send nothing: {st}");
    let r = net.bunker(&["propose", "--bunker", &bunker, "--key", &keys[2], "--pending", &other, "--yes", "set-threshold", "--threshold", "2"]);
    assert!(r.0 && r.2.contains("WARNING: the pending proposal") && r.2.contains("set-threshold --threshold 2"), "{}", r.2);
    let st = net.ok(&["status", "--bunker", &bunker]);
    assert!(st.contains("approvals: 1 of 2"), "{st}");
    let before = net.balance(&to);
    let r = net.bunker(&["execute", "--bunker", &bunker, "--withdrawer", &w_file, "--oneshot", "--yes"]);
    assert!(r.0, "the replaced proposal must still execute from its signatures: {}", r.2);
    assert_eq!(net.balance(&to), before + 1000);

    // the CLI reads the logs of a landed v1 (one-shot) transaction, so an on-chain failure is
    // attributed to the right program (errors::fetch_logs; max_supported_transaction_version 1)
    let sig: solana_signature::Signature = r
        .2
        .lines()
        .find_map(|l| l.strip_prefix("tx: "))
        .expect("tx line")
        .trim()
        .parse()
        .unwrap();
    let rpc = solana_rpc_client::rpc_client::RpcClient::new_with_commitment(
        net.url.clone(),
        solana_commitment_config::CommitmentConfig::confirmed(),
    );
    let logs = stake_bunker_cli::errors::fetch_logs(&rpc, &sig).expect("logs of the v1 transaction");
    assert!(logs.iter().any(|l| l.starts_with(&format!("Program {PROGRAM_ID} invoke"))), "{logs:?}");
}

#[test]
#[ignore]
fn lock_stake_refuses_foreign_custodian() {
    let net = Net::start("foreign");
    let (bunker, _keys, _pubs) = net.init("2", 3);
    let (w_file, w_pk) = net.withdrawer("withdrawer.keypair.json");
    net.solana(&["transfer", &w_pk, "1", "--allow-unfunded-recipient"]);
    let custodian = Keypair::new().pubkey().to_string();
    let stake_kp = Keypair::new();
    let stake_file = net.path("foreign-stake.keypair.json");
    write_keypair_file(&stake_kp, &stake_file).unwrap();
    net.solana(&["create-stake-account", &stake_file, "2", "--custodian", &custodian, "--lockup-date", "2099-01-01T00:00:00Z", "--stake-authority", &w_pk, "--withdraw-authority", &w_pk]);
    let stake = stake_kp.pubkey().to_string();
    let r = net.bunker(&["lock-stake", "--bunker", &bunker, "--stake", &stake, "--withdrawer", &w_file]);
    assert!(!r.0);
    assert!(
        r.2.contains(&format!("stake account is already locked by custodian {custodian} until 2099-01-01T00:00:00Z")),
        "{}",
        r.2
    );
}

#[test]
#[ignore]
fn lock_stake_refuses_unverified_bunker_and_dangerous_proposals() {
    let net = Net::start("unverified");
    let (w_file, w_pk) = net.withdrawer("withdrawer.keypair.json");
    net.solana(&["transfer", &w_pk, "1", "--allow-unfunded-recipient"]);
    let stake = Keypair::new().pubkey().to_string();

    // an address that is not a bunker at all
    let nothing = Keypair::new().pubkey().to_string();
    let r = net.bunker(&["lock-stake", "--bunker", &nothing, "--stake", &stake, "--withdrawer", &w_file]);
    assert!(!r.0 && r.2.contains("not a bunker"), "{}", r.2);
    // a system-owned account that has funds
    let r = net.bunker(&["lock-stake", "--bunker", &w_pk, "--stake", &stake, "--withdrawer", &w_file]);
    assert!(!r.0 && r.2.contains("not owned by the bunker program"), "{}", r.2);

    let (bunker, keys, _pubs) = net.init("2", 3);

    // dangerous proposals are refused before anything is sent
    let r = net.bunker(&["propose", "--bunker", &bunker, "--key", &keys[0], "authorize-withdrawer", "--stake", &stake, "--new-withdrawer", &bunker]);
    assert!(!r.0 && r.2.contains("off-curve"), "{}", r.2);
    let r = net.bunker(&["propose", "--bunker", &bunker, "--key", &keys[0], "withdraw", "--stake", &stake, "--to", &bunker, "--lamports", "1"]);
    assert!(!r.0 && r.2.contains("--force"), "{}", r.2);
    net.ok(&["propose", "--bunker", &bunker, "--key", &keys[0], "--file-only", "withdraw", "--stake", &stake, "--to", &bunker, "--lamports", "1", "--force"]);

    // the approver's machine re-runs the checks on the bytes in the pending file
    let r = net.bunker(&["execute", "--bunker", &bunker, "--withdrawer", &w_file, "--oneshot", "--key", &keys[1], "--key", &keys[2], "--yes"]);
    assert!(!r.0 && r.2.contains("bunker address") && r.2.contains("--force"), "{}", r.2);

    // no --yes and no terminal (stdin is not a tty under the test harness): refuse before anything
    let o = Command::new(BUNKER)
        .current_dir(&net.dir)
        .args(["--url", &net.url, "--keypair"])
        .arg(&net.payer)
        .args(["approve", "--bunker", &bunker, "--key", &keys[1]])
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert!(!o.status.success() && String::from_utf8_lossy(&o.stderr).contains("--yes"), "{}", String::from_utf8_lossy(&o.stderr));
}

#[test]
#[ignore]
fn lock_stake_and_migrate_refuse_untrusted_bunkers() {
    let net = Net::start("untrusted");
    // someone else's bunker (a phisher's): created by another keypair
    let other = Keypair::new();
    let other_file = net.path("other.keypair.json");
    write_keypair_file(&other, &other_file).unwrap();
    net.solana(&["transfer", &other.pubkey().to_string(), "2", "--allow-unfunded-recipient"]);
    let (theirs, _their_keys, their_pubs) = net.init_as(&other_file, "2", 3);
    let (mine, my_keys, _) = net.init("2", 3);

    let (w_file, w_pk) = net.withdrawer("withdrawer.keypair.json");
    net.solana(&["transfer", &w_pk, "1", "--allow-unfunded-recipient"]);
    let o = net.ok(&["create-stake", "--bunker", &theirs, "--sol", "3", "--vote", &net.vote, "--withdrawer", &w_file]);
    let stake = stake_addr(&o);
    let lock = |extra: &[&str]| {
        let mut a = vec!["lock-stake", "--bunker", theirs.as_str(), "--stake", stake.as_str(), "--withdrawer", w_file.as_str()];
        a.extend_from_slice(extra);
        net.bunker(&a)
    };

    // 1. not ours, no expectation: refused, with the fingerprints to compare
    let r = lock(&[]);
    assert!(!r.0 && r.2.contains("refusing to trust") && r.2.contains("key 0: ") && r.2.contains("key 2: "), "{}", r.2);
    assert!(net.solana(&["stake-account", &stake]).contains("Custodian: 11111111111111111111111111111111") || !net.solana(&["stake-account", &stake]).contains(&theirs));

    // 2. a program id other than the built-in one needs --custom-program (or the trust flag)
    let r = net.bunker_with(&net.payer.to_string_lossy(), false, &["lock-stake", "--bunker", &mine, "--stake", &stake, "--withdrawer", &w_file]);
    assert!(!r.0 && r.2.contains("WARNING") && r.2.contains("not the built-in one"), "{}", r.2);

    // 3. migrate-custodian to their bunker is refused the same way
    let fake_stake = Keypair::new().pubkey().to_string();
    let r = net.bunker(&["propose", "--bunker", &mine, "--key", &my_keys[0], "--file-only", "migrate-custodian", "--stake", &fake_stake, "--new-custodian", &theirs]);
    assert!(!r.0 && r.2.contains("refusing to trust") && r.2.contains("--force does not override"), "{}", r.2);
    // --force must NOT downgrade the refusal of a structurally valid, untrusted bunker
    let r = net.bunker(&["propose", "--bunker", &mine, "--key", &my_keys[0], "--file-only", "--force", "migrate-custodian", "--stake", &fake_stake, "--new-custodian", &theirs]);
    assert!(!r.0 && r.2.contains("--force does not override"), "{}", r.2);
    // ... while a non-bunker custodian (a plain wallet) is refused without --force and allowed with it
    let wallet = Keypair::new().pubkey().to_string();
    let r = net.bunker(&["propose", "--bunker", &mine, "--key", &my_keys[0], "--file-only", "migrate-custodian", "--stake", &fake_stake, "--new-custodian", &wallet]);
    assert!(!r.0 && r.2.contains("not a bunker"), "{}", r.2);
    net.ok(&["propose", "--bunker", &mine, "--key", &my_keys[0], "--file-only", "--force", "migrate-custodian", "--stake", &fake_stake, "--new-custodian", &wallet]);
    // ... but with their keys as expected keys it goes through
    let mut a = vec!["propose", "--bunker", mine.as_str(), "--key", my_keys[0].as_str(), "--file-only", "migrate-custodian", "--stake", fake_stake.as_str(), "--new-custodian", theirs.as_str()];
    for p in &their_pubs {
        a.push("--expect-key");
        a.push(p);
    }
    net.ok(&a);
    // approvers re-run the trust gate on the file: without the expected keys they refuse to
    // sign (hard: --force does not help), with them they sign
    let r = net.bunker(&["sign", "--bunker", &mine, "--key", &my_keys[1], "--yes", "--force"]);
    assert!(!r.0 && r.2.contains("refusing to trust"), "{}", r.2);
    let r = net.bunker(&["execute", "--bunker", &mine, "--oneshot", "--key", &my_keys[1], "--yes"]);
    assert!(!r.0 && r.2.contains("refusing to trust"), "{}", r.2);
    let mut a = vec!["sign", "--bunker", mine.as_str(), "--key", my_keys[1].as_str(), "--yes"];
    for p in &their_pubs {
        a.push("--expect-key");
        a.push(p);
    }
    net.ok(&a);

    // 4. the keys given do not match: refused even though the bunker is structurally fine
    let r = lock(&["--expect-key", &their_pubs[0]]);
    assert!(!r.0, "{}", r.2);

    // 5. matching keys, or the explicit flag, proceed
    let mut args = vec!["lock-stake", "--bunker", theirs.as_str(), "--stake", stake.as_str(), "--withdrawer", w_file.as_str()];
    for p in &their_pubs {
        args.push("--expect-key");
        args.push(p);
    }
    net.ok(&args);
    assert!(net.solana(&["stake-account", &stake]).contains(&format!("Custodian: {theirs}")));
}

/// Finds out what a v1 transaction needs as loaded-accounts-data-size on a real validator.
/// Uses the worst-case account set (withdraw: stake program, sysvars, our program, the stake).
/// Prints one line per candidate limit; asserts the CLI's built-in default works.
#[test]
#[ignore]
fn v1_loaded_accounts_size_probe() {
    let net = Net::start("v1probe");
    let (bunker, keys, _pubs) = net.init("2", 3);
    let (w_file, w_pk) = net.withdrawer("withdrawer.keypair.json");
    net.solana(&["transfer", &w_pk, "1", "--allow-unfunded-recipient"]);
    let o = net.ok(&["create-stake", "--bunker", &bunker, "--sol", "3", "--vote", &net.vote, "--withdrawer", &w_file]);
    let stake = stake_addr(&o);
    net.ok(&["lock-stake", "--bunker", &bunker, "--stake", &stake, "--withdrawer", &w_file]);
    let to = Keypair::new().pubkey().to_string();
    // far more than the stake holds: the stake program rejects it, but only if the loader let it run
    net.ok(&["propose", "--bunker", &bunker, "--key", &keys[0], "--file-only", "withdraw", "--stake", &stake, "--to", &to, "--lamports", "99000000000000"]);
    let mut results = Vec::new();
    for limit in ["0", "1", "20000", "100000", "300000", "320000", "340000", "360000", "380000", "400000", "600000", "2000000", "67108864"] {
        let r = net.bunker(&["execute", "--bunker", &bunker, "--withdrawer", &w_file, "--oneshot", "--key", &keys[1], "--key", &keys[2], "--yes", "--loaded-accounts-data-size", limit]);
        results.push((limit, r.2.trim().to_string()));
    }
    println!("=== V1_LOADED_SIZE_PROBE ===");
    for (limit, e) in &results {
        println!("limit {limit:>9}: {e}");
    }
    let dflt = net.bunker(&["execute", "--bunker", &bunker, "--withdrawer", &w_file, "--oneshot", "--key", &keys[1], "--key", &keys[2], "--yes"]);
    println!("default: {}", dflt.2.trim());
    assert!(dflt.2.contains("stake program failed"), "default limit must let the transaction run: {}", dflt.2);
}
