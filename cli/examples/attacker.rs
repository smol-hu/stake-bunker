//! Demo helper (devnet-demo.sh): an attacker who holds only the stake's withdraw key tries one
//! action on a bunker-locked stake. The transaction is sent with skip-preflight so it lands (and
//! fails) on chain. We take the signature from our own send, wait for its status, and exit 0 only
//! if the on-chain error is EXACTLY the expected one for that attack (anything else, including
//! success, exits 1):
//!   withdraw        InstructionError(0, Custom(1))   stake LockupInForce
//!   authorize       InstructionError(0, Custom(7))   stake CustodianMissing
//!   set-lockup      InstructionError(0, MissingRequiredSignature)   (withdraw key in the custodian slot)
//! Usage: attacker <rpc-url> <fee-payer.json> <stake> <withdraw-key.json> <withdraw|authorize|set-lockup> <other-pubkey>
//! Output: line 1 = signature, line 2 = the on-chain error.
use solana_instruction::error::InstructionError;
use solana_keypair::read_keypair_file;
use solana_pubkey::Pubkey;
use solana_rpc_client::rpc_client::RpcClient;
use solana_rpc_client_api::config::RpcSendTransactionConfig;
use solana_signer::Signer;
use solana_stake_interface::{
    instruction::{self as stake_ix, LockupArgs},
    state::StakeAuthorize,
};
use solana_transaction::Transaction;
use solana_transaction_error::TransactionError;

fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() != 7 {
        eprintln!("usage: attacker <rpc-url> <fee-payer.json> <stake> <withdraw-key.json> <withdraw|authorize|set-lockup> <other-pubkey>");
        std::process::exit(2);
    }
    let rpc = RpcClient::new(a[1].clone());
    let payer = read_keypair_file(&a[2]).unwrap();
    let stake: Pubkey = a[3].parse().unwrap();
    let w = read_keypair_file(&a[4]).unwrap();
    let other: Pubkey = a[6].parse().unwrap();
    let (ix, expected) = match a[5].as_str() {
        "withdraw" => (
            stake_ix::withdraw(&stake, &w.pubkey(), &other, 10_000_000, None),
            TransactionError::InstructionError(0, InstructionError::Custom(1)),
        ),
        "authorize" => (
            stake_ix::authorize(&stake, &w.pubkey(), &other, StakeAuthorize::Withdrawer, None),
            TransactionError::InstructionError(0, InstructionError::Custom(7)),
        ),
        "set-lockup" => (
            // the withdraw key signs in the custodian slot: the only signature this attacker has
            stake_ix::set_lockup(&stake, &LockupArgs { unix_timestamp: Some(0), epoch: Some(0), custodian: None }, &w.pubkey()),
            TransactionError::InstructionError(0, InstructionError::MissingRequiredSignature),
        ),
        other => {
            eprintln!("unknown attack {other}");
            std::process::exit(2);
        }
    };
    let bh = rpc.get_latest_blockhash().unwrap();
    let tx = Transaction::new_signed_with_payer(&[ix], Some(&payer.pubkey()), &[&payer, &w], bh);
    let sig = rpc
        .send_transaction_with_config(&tx, RpcSendTransactionConfig { skip_preflight: true, ..Default::default() })
        .unwrap();
    println!("{sig}");
    for _ in 0..40 {
        std::thread::sleep(std::time::Duration::from_secs(1));
        if let Some(st) = rpc.get_signature_statuses(&[sig]).unwrap().value.into_iter().next().flatten() {
            match st.err {
                Some(e) if e == expected => {
                    println!("failed on chain as expected: {e:?}");
                    return;
                }
                Some(e) => {
                    println!("failed on chain with {e:?}, EXPECTED {expected:?}");
                    std::process::exit(1);
                }
                None => {
                    println!("attacker transaction SUCCEEDED");
                    std::process::exit(1);
                }
            }
        }
    }
    println!("transaction {sig} not confirmed in 40 s");
    std::process::exit(1);
}
