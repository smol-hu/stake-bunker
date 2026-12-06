mod common;

use common::Harness;
use solana_instruction::error::InstructionError;
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_stake_interface::{
    error::StakeError,
    instruction as stake_ix,
    instruction::LockupArgs,
    state::StakeAuthorize,
};
use solana_transaction_error::TransactionError;

fn custom_err(res: litesvm::types::TransactionResult) -> InstructionError {
    match res.expect_err("expected failure").err {
        TransactionError::InstructionError(_, e) => e,
        other => panic!("unexpected tx error: {other:?}"),
    }
}

#[test]
fn withdrawer_alone_cannot_withdraw_or_reauthorize_under_lockup() {
    let mut h = Harness::new();
    let w = Keypair::new();
    let custodian = Keypair::new();
    let dest = Keypair::new().pubkey();
    let reserve = h.rent_reserve();
    let stake = h.create_locked_stake(&w, custodian.pubkey(), reserve + 1_000_000);

    // withdraw signed only by W, no custodian account -> LockupInForce
    // (observed errors across this test: LockupInForce, MissingRequiredSignature,
    // CustodianMissing; CustodianSignatureMissing never appears)
    let ix = stake_ix::withdraw(&stake, &w.pubkey(), &dest, 1_000, None);
    let e = custom_err(h.send(&[ix], &[&w]));
    assert_eq!(e, InstructionError::Custom(StakeError::LockupInForce as u32));

    // withdraw with the custodian account listed but not signing -> MissingRequiredSignature
    let mut ix = stake_ix::withdraw(&stake, &w.pubkey(), &dest, 1_000, Some(&custodian.pubkey()));
    ix.accounts.last_mut().unwrap().is_signer = false;
    let e = custom_err(h.send(&[ix], &[&w]));
    assert_eq!(e, InstructionError::MissingRequiredSignature);

    // authorize(Withdrawer) signed only by W, no custodian account -> CustodianMissing
    let new_w = Keypair::new().pubkey();
    let ix = stake_ix::authorize(&stake, &w.pubkey(), &new_w, StakeAuthorize::Withdrawer, None);
    let e = custom_err(h.send(&[ix], &[&w]));
    assert_eq!(e, InstructionError::Custom(StakeError::CustodianMissing as u32));

    // authorize(Withdrawer) with the custodian account listed but not signing -> CustodianMissing
    let mut ix = stake_ix::authorize(&stake, &w.pubkey(), &new_w, StakeAuthorize::Withdrawer, Some(&custodian.pubkey()));
    ix.accounts.last_mut().unwrap().is_signer = false;
    let e = custom_err(h.send(&[ix], &[&w]));
    assert_eq!(e, InstructionError::Custom(StakeError::CustodianMissing as u32));

    // set_lockup with W standing in as the custodian -> W is not the custodian
    let args = LockupArgs { unix_timestamp: Some(0), epoch: Some(0), custodian: None };
    let ix = stake_ix::set_lockup(&stake, &args, &w.pubkey());
    let e = custom_err(h.send(&[ix], &[&w]));
    assert_eq!(e, InstructionError::MissingRequiredSignature);

    // nothing moved
    assert_eq!(h.balance(&dest), 0);

    // withdraw succeeds when the custodian also signs
    let ix = stake_ix::withdraw(&stake, &w.pubkey(), &dest, 1_000_000, Some(&custodian.pubkey()));
    h.send(&[ix], &[&w, &custodian]).expect("custodian co-signed withdraw");
    assert_eq!(h.balance(&dest), 1_000_000);

    // positive control: the same set_lockup succeeds when the custodian signs
    let ix = stake_ix::set_lockup(&stake, &args, &custodian.pubkey());
    h.send(&[ix], &[&custodian]).expect("custodian-signed set_lockup");
}

#[test]
fn deactivated_stake_is_still_locked_without_custodian() {
    let mut h = Harness::new();
    let w = Keypair::new();
    let custodian = Keypair::new();
    let dest = Keypair::new().pubkey();
    let reserve = h.rent_reserve();
    let stake = h.create_locked_stake(&w, custodian.pubkey(), reserve + 2_000_000_000);
    let vote = h.create_vote_account();

    h.delegate(&stake, &w, &vote).expect("delegate");
    h.warp_epochs(2);
    h.deactivate(&stake, &w).expect("deactivate");
    h.warp_epochs(2);

    // fully deactivated, but the lockup still blocks W alone
    let ix = stake_ix::withdraw(&stake, &w.pubkey(), &dest, 1_000_000, None);
    let e = custom_err(h.send(&[ix], &[&w]));
    assert_eq!(e, InstructionError::Custom(StakeError::LockupInForce as u32));

    // full drain works with the custodian
    let all = h.balance(&stake);
    let ix = stake_ix::withdraw(&stake, &w.pubkey(), &dest, all, Some(&custodian.pubkey()));
    h.send(&[ix], &[&w, &custodian]).expect("custodian co-signed full withdraw");
    assert_eq!(h.balance(&dest), all);
}
