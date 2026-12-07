//! ExecuteWithSigs (tag 6): the action and the Falcon signatures in ONE v1 transaction
//! (two signatures alone are ~1.3 KB, over the legacy 1232-byte limit), plus the
//! cross-check between the program's hand parser and `stake_bunker_core::Action`.

mod common;

use common::{approve_hash, stake::*, PROGRAM_ID};
use solana_instruction::{error::InstructionError, AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_pubkey::Pubkey;
use solana_signer::Signer;
use stake_bunker_cli::{
    falcon_keys::FalconKey,
    tx::{ix_add_key, ix_approve, ix_execute, ix_execute_with_sigs, ix_init, ix_propose},
};
use stake_bunker_core::{action_hash, approval_message, Action, MAX_ENCODED_LEN};
use stake_bunker_program::BunkerError;

const CU: u32 = 600_000;
const LEGACY_LIMIT: usize = 1232;
const V1_LIMIT: usize = 4096;

fn encode(a: &Action) -> Vec<u8> {
    let mut buf = [0u8; MAX_ENCODED_LEN];
    let n = a.encode(&mut buf);
    buf[..n].to_vec()
}

impl Fixture {
    /// Signatures by `idxs` over the CURRENT nonce and `a`'s hash.
    fn sigs_for(&self, a: &Action, idxs: &[usize]) -> Vec<(u8, [u8; 666])> {
        let hash = action_hash(&encode(a));
        let msg = approval_message(PROGRAM_ID.as_array(), self.bunker.as_array(), self.st().nonce, &hash);
        idxs.iter().map(|&i| (i as u8, self.keys[i].sign(&msg))).collect()
    }
    fn oneshot(
        &mut self,
        a: &Action,
        sigs: &[(u8, [u8; 666])],
        accounts: &[AccountMeta],
        signers: &[&Keypair],
    ) -> (Res, usize) {
        let ix = ix_execute_with_sigs(&PROGRAM_ID, &self.bunker, a, sigs, accounts);
        self.h.send_v1(&[ix], signers, CU)
    }
}

fn garbage_sig() -> [u8; 666] {
    let mut s = [0x5au8; 666];
    s[0] = 0x39; // Falcon-512 header byte
    s
}

#[test]
fn oneshot_withdraw_with_two_sigs_in_v1_tx() {
    let mut f = setup();
    let (stake, w) = (f.stake, f.w.insecure_clone());
    let to = Pubkey::new_unique();
    let a = withdraw(&stake, &to, SOL);
    let before = f.st();
    let sigs = f.sigs_for(&a, &[0, 2]);
    let (res, size) = f.oneshot(&a, &sigs, &withdraw_accounts(&stake, &to, &w.pubkey()), &[&w]);
    assert!(size > LEGACY_LIMIT && size <= V1_LIMIT, "tx size {size}");
    let meta = res.expect("one-shot withdraw");
    println!("ONESHOT_WITHDRAW_2SIGS tx_bytes={size} cu={}", meta.compute_units_consumed);
    assert_eq!(f.h.balance(&to), SOL);
    let after = f.st();
    assert_eq!((after.pending, after.approvals), (0, 0));
    assert_eq!(after.nonce, before.nonce + 1);
}

#[test]
fn oneshot_replace_key_with_three_sigs_is_the_largest_shape() {
    let mut f = setup();
    let fresh = FalconKey::generate();
    let a = Action::ReplaceKey { index: 2, raw_pk: fresh.pk };
    let sigs = f.sigs_for(&a, &[0, 1, 2]);
    // The CLI's limit for 3 signatures (`cli/src/main.rs`: 200_000 * sigs + 100_000). Falcon
    // verify costs depend on the signature; three slow ones can pass 600k (seen under Lean).
    const CU_3_SIGS: u32 = 700_000;
    let ix = ix_execute_with_sigs(&PROGRAM_ID, &f.bunker, &a, &sigs, &[]);
    let (res, size) = f.h.send_v1(&[ix], &[], CU_3_SIGS);
    assert!(size > LEGACY_LIMIT && size <= V1_LIMIT, "tx size {size}");
    let meta = res.expect("one-shot replace key");
    println!("ONESHOT_REPLACE_KEY_3SIGS tx_bytes={size} cu={}", meta.compute_units_consumed);
    // CU_3_SIGS (the tx limit) can never fail here; pin a real margin below it instead
    assert!(
        meta.compute_units_consumed <= 650_000,
        "cu {} over 650_000 (observed peak: 604k Lean, 596k Rust; tx limit {CU_3_SIGS})",
        meta.compute_units_consumed
    );
    f.keys[2] = fresh;
    // the new key works for a later one-shot (slot 2 signs with the replaced key)
    let a = Action::SetThreshold { threshold: 3 };
    let sigs = f.sigs_for(&a, &[2, 0]);
    f.oneshot(&a, &sigs, &[], &[]).0.expect("new key signs");
}

#[test]
fn oneshot_duplicate_key_index_rejected() {
    let mut f = setup();
    let (stake, w) = (f.stake, f.w.insecure_clone());
    let to = Pubkey::new_unique();
    let a = withdraw(&stake, &to, SOL);
    let accts = withdraw_accounts(&stake, &to, &w.pubkey());
    let before = f.st();
    // one holder signs twice under the same slot: both signatures are valid
    let one = f.sigs_for(&a, &[1]);
    let twice = vec![one[0], one[0]];
    let r = f.oneshot(&a, &twice, &accts, &[&w]).0;
    assert_eq!(bunker_err(r), is(BunkerError::AlreadyApproved));
    assert_eq!(f.st(), before);
    assert_eq!(f.h.balance(&to), 0);
}

#[test]
fn oneshot_below_threshold_rejected() {
    let mut f = setup();
    let (stake, w) = (f.stake, f.w.insecure_clone());
    let to = Pubkey::new_unique();
    let a = withdraw(&stake, &to, SOL);
    let accts = withdraw_accounts(&stake, &to, &w.pubkey());
    for idxs in [&[][..], &[0][..]] {
        let sigs = f.sigs_for(&a, idxs);
        let r = f.oneshot(&a, &sigs, &accts, &[&w]).0;
        assert_eq!(bunker_err(r), is(BunkerError::InsufficientApprovals));
    }
    assert_eq!(f.h.balance(&to), 0);
}

#[test]
fn oneshot_more_sigs_than_keys_rejected() {
    let mut f = setup();
    let (stake, w) = (f.stake, f.w.insecure_clone());
    let a = withdraw(&stake, &w.pubkey(), SOL);
    let mut sigs = f.sigs_for(&a, &[0, 1, 2]);
    sigs.push(sigs[0]);
    let r = f.oneshot(&a, &sigs, &withdraw_accounts(&stake, &w.pubkey(), &w.pubkey()), &[&w]).0;
    assert_eq!(bunker_err(r), InstructionError::InvalidInstructionData);
}

#[test]
fn oneshot_key_index_out_of_range_rejected() {
    let mut f = setup();
    let a = Action::SetThreshold { threshold: 1 };
    let mut sigs = f.sigs_for(&a, &[0, 1]);
    sigs[1].0 = 3; // key_count is 3: slots 0..=2
    let r = f.oneshot(&a, &sigs, &[], &[]).0;
    assert_eq!(bunker_err(r), is(BunkerError::KeyIndexOutOfRange));
    sigs[1].0 = 255;
    let r = f.oneshot(&a, &sigs, &[], &[]).0;
    assert_eq!(bunker_err(r), is(BunkerError::KeyIndexOutOfRange));
}

#[test]
fn oneshot_truncated_data_rejected() {
    let mut f = setup();
    let a = Action::SetThreshold { threshold: 1 };
    let sigs = f.sigs_for(&a, &[0, 1]);
    let mut ix = ix_execute_with_sigs(&PROGRAM_ID, &f.bunker, &a, &sigs, &[]);
    ix.data.truncate(1 + 1 + 667 + 300); // second signature cut short
    let r = f.h.send_v1(&[ix], &[], CU).0;
    assert_eq!(bunker_err(r), InstructionError::InvalidInstructionData);
}

#[test]
fn oneshot_attacker_garbage_sigs_rejected() {
    let mut f = setup();
    let (stake, w) = (f.stake, f.w.insecure_clone());
    let thief = Pubkey::new_unique();
    let a = withdraw(&stake, &thief, SOL);
    let accts = withdraw_accounts(&stake, &thief, &w.pubkey());
    let before = f.st();
    // garbage for both slots
    let g = vec![(0u8, garbage_sig()), (1u8, garbage_sig())];
    assert_eq!(bunker_err(f.oneshot(&a, &g, &accts, &[&w]).0), is(BunkerError::BadSignature));
    // one genuine signature plus one garbage: still below quorum of valid sigs
    let mut mixed = f.sigs_for(&a, &[0]);
    mixed.push((1, garbage_sig()));
    assert_eq!(bunker_err(f.oneshot(&a, &mixed, &accts, &[&w]).0), is(BunkerError::BadSignature));
    // a valid signature placed under another holder's slot
    let mut swapped = f.sigs_for(&a, &[0, 1]);
    swapped[1].0 = 2;
    assert_eq!(bunker_err(f.oneshot(&a, &swapped, &accts, &[&w]).0), is(BunkerError::BadSignature));
    assert_eq!(f.st(), before);
    assert_eq!(f.h.balance(&thief), 0);
}

#[test]
fn oneshot_sigs_bind_to_the_action() {
    // quorum signed a harmless withdrawal; the same signatures cannot carry another one
    let mut f = setup();
    let (stake, w) = (f.stake, f.w.insecure_clone());
    let to = Pubkey::new_unique();
    let thief = Pubkey::new_unique();
    let signed = withdraw(&stake, &to, SOL);
    let sigs = f.sigs_for(&signed, &[0, 1]);
    let other = withdraw(&stake, &thief, SOL);
    let r = f.oneshot(&other, &sigs, &withdraw_accounts(&stake, &thief, &w.pubkey()), &[&w]).0;
    assert_eq!(bunker_err(r), is(BunkerError::BadSignature));
    assert_eq!(f.h.balance(&thief), 0);
}

#[test]
fn oneshot_sigs_are_single_use() {
    let mut f = setup();
    let (stake, w) = (f.stake, f.w.insecure_clone());
    let to = Pubkey::new_unique();
    let a = withdraw(&stake, &to, SOL);
    let accts = withdraw_accounts(&stake, &to, &w.pubkey());
    let sigs = f.sigs_for(&a, &[0, 1]);
    f.oneshot(&a, &sigs, &accts, &[&w]).0.expect("first");
    // replay of the identical instruction: the nonce moved on
    let r = f.oneshot(&a, &sigs, &accts, &[&w]).0;
    assert_eq!(bunker_err(r), is(BunkerError::BadSignature));
    assert_eq!(f.h.balance(&to), SOL);
}

#[test]
fn oneshot_invalidates_pending_proposal() {
    let mut f = setup();
    let (stake, w) = (f.stake, f.w.insecure_clone());
    // an earlier proposal with one approval is pending, one more approval from quorum
    let pending = withdraw(&stake, &Pubkey::new_unique(), SOL);
    f.approve_all(&pending, &[0]);
    let st = f.st();
    assert_eq!((st.pending, st.approvals), (1, 0b001));

    let to = Pubkey::new_unique();
    let a = withdraw(&stake, &to, SOL);
    let sigs = f.sigs_for(&a, &[1, 2]);
    f.oneshot(&a, &sigs, &withdraw_accounts(&stake, &to, &w.pubkey()), &[&w]).0.expect("one-shot");
    let after = f.st();
    assert_eq!((after.pending, after.approvals), (0, 0));
    assert_eq!(after.nonce, st.nonce + 1);

    // the old proposal cannot be completed: no approval, no execute
    let sig = f.keys[1].sign(&approval_message(PROGRAM_ID.as_array(), f.bunker.as_array(), st.pn, &st.hash));
    let r = f.h.send(&[common::budget(), ix_approve(&PROGRAM_ID, &f.bunker, 1, &sig)], &[]);
    assert_eq!(bunker_err(r), is(BunkerError::NoPending));
    let r = f.exec(&pending, &withdraw_accounts(&stake, &Pubkey::new_unique(), &w.pubkey()), &[&w]);
    assert_eq!(bunker_err(r), is(BunkerError::NoPending));
}

#[test]
fn hostile_propose_does_not_stop_an_in_flight_oneshot() {
    // SPEC I5/I6 (security review I-1): signatures are collected at nonce N; a single key
    // holder (here k2) proposing something else in the meantime does not move N, so the
    // one-shot still executes.
    let mut f = setup();
    let (stake, w) = (f.stake, f.w.insecure_clone());
    let to = Pubkey::new_unique();
    let a = withdraw(&stake, &to, SOL);
    let sigs = f.sigs_for(&a, &[0, 1]);
    let n = f.st().nonce;
    for junk in [[9u8; 32], [8u8; 32]] {
        let m = approval_message(PROGRAM_ID.as_array(), f.bunker.as_array(), n, &junk);
        let sig = f.keys[2].sign(&m);
        f.h.send(&[common::budget(), ix_propose(&PROGRAM_ID, &f.bunker, &junk, 2, &sig)], &[])
            .expect("hostile propose lands");
    }
    assert_eq!((f.st().pending, f.st().nonce), (1, n));
    f.oneshot(&a, &sigs, &withdraw_accounts(&stake, &to, &w.pubkey()), &[&w]).0.expect("one-shot still executes");
    assert_eq!(f.h.balance(&to), SOL);
    assert_eq!((f.st().pending, f.st().nonce), (0, n + 1));
}

#[test]
fn keyless_relander_can_flip_pending_but_not_stop_the_oneshot() {
    // Anyone who saw a holder's signature at N can re-land it as a Propose and flip the pending
    // proposal (legacy path griefing); the v1 one-shot is unaffected.
    let mut f = setup();
    let (stake, w) = (f.stake, f.w.insecure_clone());
    let first = withdraw(&stake, &Pubkey::new_unique(), SOL);
    let h_first = f.approve_all(&first, &[0]);
    let n = f.st().nonce;
    let seen = f.keys[0].sign(&approval_message(PROGRAM_ID.as_array(), f.bunker.as_array(), n, &h_first));
    // holders move on to B (k1 proposes); the observer flips pending back to `first`
    let to = Pubkey::new_unique();
    let b = withdraw(&stake, &to, SOL);
    let hb = action_hash(&encode(&b));
    let k1b = f.keys[1].sign(&approval_message(PROGRAM_ID.as_array(), f.bunker.as_array(), n, &hb));
    f.h.send(&[common::budget(), ix_propose(&PROGRAM_ID, &f.bunker, &hb, 1, &k1b)], &[]).unwrap();
    f.h.send(&[common::budget(), ix_propose(&PROGRAM_ID, &f.bunker, &h_first, 0, &seen)], &[])
        .expect("keyless re-land flips pending");
    assert_eq!((f.st().hash, f.st().approvals), (h_first, 0b001));
    // B goes through as a one-shot with k1's signature plus k2's
    let mut sigs = vec![(1u8, k1b)];
    sigs.extend(f.sigs_for(&b, &[2]));
    f.oneshot(&b, &sigs, &withdraw_accounts(&stake, &to, &w.pubkey()), &[&w]).0.expect("one-shot");
    assert_eq!(f.h.balance(&to), SOL);
    assert_eq!((f.st().pending, f.st().nonce), (0, n + 1));
}

#[test]
fn oneshot_on_unfinalized_bunker_rejected() {
    let mut h = common::Harness::new();
    let me = Keypair::new();
    let keys: Vec<FalconKey> = (0..2).map(|_| FalconKey::generate()).collect();
    h.send(&[ix_init(&PROGRAM_ID, &h.payer.pubkey(), &me.pubkey(), &ID, 2, 2)], &[&me]).unwrap();
    for (i, k) in keys.iter().enumerate() {
        h.send(&[ix_add_key(&PROGRAM_ID, &me.pubkey(), &ID, i as u8, &k.pk)], &[&me]).unwrap();
    }
    let bunker = stake_bunker_cli::tx::bunker_pda(&PROGRAM_ID, &me.pubkey(), &ID).0;
    let a = Action::SetThreshold { threshold: 1 };
    let msg = approval_message(PROGRAM_ID.as_array(), bunker.as_array(), 0, &action_hash(&encode(&a)));
    let sigs: Vec<_> = keys.iter().enumerate().map(|(i, k)| (i as u8, k.sign(&msg))).collect();
    let ix = ix_execute_with_sigs(&PROGRAM_ID, &bunker, &a, &sigs, &[]);
    let r = h.send_v1(&[ix], &[], CU).0;
    assert_eq!(bunker_err(r), is(BunkerError::NotFinalized));
}

#[test]
fn oneshot_keeps_stake_account_checks() {
    // the one-shot path runs the same strict account and withdrawer checks as Execute,
    // and a failure reverts the nonce bump too
    let mut f = setup();
    let (stake, w) = (f.stake, f.w.insecure_clone());
    let to = Pubkey::new_unique();
    let a = withdraw(&stake, &to, SOL);
    let before = f.st();
    let mut accts = withdraw_accounts(&stake, &to, &w.pubkey());
    accts[1] = AccountMeta::new(Pubkey::new_unique(), false); // recipient not the one signed
    let sigs = f.sigs_for(&a, &[0, 1]);
    let r = f.oneshot(&a, &sigs, &accts, &[&w]).0;
    assert_eq!(bunker_err(r), is(BunkerError::AccountMismatch));
    let mut accts = withdraw_accounts(&stake, &to, &w.pubkey());
    accts.pop();
    let r = f.oneshot(&a, &sigs, &accts, &[&w]).0;
    assert_eq!(bunker_err(r), NOT_ENOUGH_ACCOUNT_KEYS);
    assert_eq!(f.st(), before);
}

// ---------------------------------------------------------------- carry-overs

#[test]
fn authorize_withdrawer_to_the_bunker_itself_is_rejected() {
    let mut f = setup();
    let (stake, w) = (f.stake, f.w.insecure_clone());
    let a = Action::AuthorizeWithdrawer { stake: stake.to_bytes(), new_withdrawer: f.bunker.to_bytes() };
    let accts = authorize_accounts(&stake, &w.pubkey());
    // via Propose/Approve/Execute
    f.approve_all(&a, &[0, 1]);
    let before = f.st();
    assert_eq!(bunker_err(f.exec(&a, &accts, &[&w])), is(BunkerError::WithdrawerIsBunker));
    assert_eq!(f.st(), before);
    // and via the one-shot
    let sigs = f.sigs_for(&a, &[0, 1]);
    let r = f.oneshot(&a, &sigs, &accts, &[&w]).0;
    assert_eq!(bunker_err(r), is(BunkerError::WithdrawerIsBunker));
    assert_eq!(meta(&f.h, &stake).withdrawer, w.pubkey());
}

/// Accounts the action needs after the bunker (what `exec` must be given).
fn accounts_for(f: &Fixture, a: &Action) -> Vec<AccountMeta> {
    match a {
        Action::Withdraw { recipient, .. } => {
            withdraw_accounts(&f.stake, &Pubkey::new_from_array(*recipient), &f.w.pubkey())
        }
        Action::AuthorizeWithdrawer { .. } => authorize_accounts(&f.stake, &f.w.pubkey()),
        Action::SetLockup { .. } => lockup_accounts(&f.stake),
        Action::ReplaceKey { .. } | Action::SetThreshold { .. } => vec![],
    }
}

/// Raw bytes through the real Execute path (propose their hash, approve, execute).
fn exec_raw(f: &mut Fixture, a: &Action, bytes: &[u8]) -> Res {
    let (accts, w) = (accounts_for(f, a), f.w.insecure_clone());
    approve_hash(&mut f.h, &f.bunker, &f.keys, &action_hash(bytes), &[0, 1]);
    let mut ix: Instruction = ix_execute(&PROGRAM_ID, &f.bunker, a, &accts);
    ix.data = [&[5u8][..], bytes].concat();
    let signers: Vec<&Keypair> = if matches!(a, Action::Withdraw { .. } | Action::AuthorizeWithdrawer { .. }) {
        vec![&w]
    } else {
        vec![]
    };
    f.h.send(&[common::budget(), ix], &signers)
}

#[test]
fn hand_parser_accepts_exactly_what_core_encodes() {
    let mut f = setup();
    let stake = f.stake;
    let bunker = f.bunker;
    let far = i64::MAX; // keeps the lockup in force so the bunker stays its custodian
    let fresh = FalconKey::generate();
    let variants = vec![
        set_lockup(&stake, None, None, None),
        set_lockup(&stake, Some(far), None, None),
        set_lockup(&stake, None, Some(u64::MAX), None),
        set_lockup(&stake, None, None, Some(bunker)),
        set_lockup(&stake, Some(far), Some(u64::MAX), Some(bunker)),
        Action::SetThreshold { threshold: 1 },
        Action::ReplaceKey { index: 2, raw_pk: fresh.pk },
        withdraw(&stake, &Pubkey::new_unique(), SOL),
        Action::AuthorizeWithdrawer { stake: stake.to_bytes(), new_withdrawer: Pubkey::new_unique().to_bytes() },
    ];
    for a in &variants {
        let bytes = encode(a);
        assert_eq!(&Action::decode(&bytes).unwrap(), a, "core round trip");
        exec_raw(&mut f, a, &bytes).unwrap_or_else(|e| panic!("{a:?} rejected: {e:?}"));
        assert_eq!(f.st().pending, 0, "{a:?} executed");
    }
    assert_eq!(f.st().pending, 0);
}

#[test]
fn hand_parser_rejects_malformed_actions() {
    let mut f = setup();
    let stake = f.stake;
    let variants = vec![
        withdraw(&stake, &Pubkey::new_unique(), SOL),
        Action::AuthorizeWithdrawer { stake: stake.to_bytes(), new_withdrawer: Pubkey::new_unique().to_bytes() },
        set_lockup(&stake, Some(1), Some(2), Some(Pubkey::new_unique())),
        set_lockup(&stake, None, None, None),
        Action::ReplaceKey { index: 2, raw_pk: FalconKey::generate().pk },
        Action::SetThreshold { threshold: 1 },
    ];
    let bad = InstructionError::InvalidInstructionData;
    for a in &variants {
        let good = encode(a);
        let mut cases: Vec<(&str, Vec<u8>)> = Vec::new();
        let mut trailing = good.clone();
        trailing.push(0);
        cases.push(("trailing byte", trailing));
        cases.push(("short body", good[..good.len() - 1].to_vec()));
        cases.push(("tag only", good[..1].to_vec()));
        if matches!(a, Action::SetLockup { .. }) {
            // each Option flag byte: 2 is neither None nor Some
            let mut off = 1 + 32;
            for (name, width) in [("unix_ts", 8), ("epoch", 8), ("custodian", 32)] {
                let mut flag2 = good.clone();
                flag2[off] = 2;
                cases.push((name, flag2));
                off += 1 + if good[off] == 1 { width } else { 0 };
            }
        }
        for (name, bytes) in cases {
            let r = exec_raw(&mut f, a, &bytes);
            assert_eq!(bunker_err(r), bad, "{a:?}: {name}");
        }
    }
}
