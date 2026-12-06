//! Action helpers: human description, the per-action Execute account list, and the guards
//! the CLI applies before it will build an action.

use solana_instruction::AccountMeta;
use solana_pubkey::Pubkey;
use solana_sdk_ids::{stake as stake_program, sysvar};
use stake_bunker_core::Action;

pub fn pk(b: &[u8; 32]) -> Pubkey {
    Pubkey::new_from_array(*b)
}

/// Human description plus any loud warnings (see `warnings`).
pub fn describe(a: &Action) -> String {
    describe_at(a, None)
}

/// `describe`, also flagging a SetThreshold that lowers `threshold_now` (the bunker's current
/// threshold). Every command that shows an action it is about to sign, send or execute uses this.
pub fn describe_at(a: &Action, threshold_now: Option<u8>) -> String {
    let mut d = describe_plain(a);
    for w in warnings(a, threshold_now) {
        d.push_str("
  !! ");
        d.push_str(&w);
    }
    d
}

/// Actions that weaken the protection, spelled out. `threshold_now` (the bunker's current
/// threshold, if known) lets a SetThreshold that lowers it be flagged too.
pub fn warnings(a: &Action, threshold_now: Option<u8>) -> Vec<String> {
    let mut out = Vec::new();
    match a {
        Action::SetLockup { unix_ts, epoch, custodian, .. } => {
            let shorter_ts = unix_ts.is_some_and(|t| t < i64::MAX);
            let shorter_epoch = epoch.is_some_and(|e| e < u64::MAX);
            if shorter_ts || shorter_epoch {
                let unlock = *unix_ts == Some(0) && *epoch == Some(0);
                let mut w = format!(
                    "WARNING: this {} the lockup (unix_ts {unix_ts:?}, epoch {epoch:?}). Once the lockup is no longer in \
                     force, the stake's withdraw key ALONE can withdraw and change the withdrawer and the lockup; no \
                     Falcon approval is needed any more",
                    if unlock { "ENDS" } else { "SHORTENS" }
                );
                if let Some(c) = custodian {
                    w.push_str(&format!(". It also moves the custodian to {} (which then has no say once the lockup ends)", pk(c)));
                }
                out.push(w);
            }
        }
        Action::SetThreshold { threshold } => {
            if *threshold == 1 {
                out.push("WARNING: threshold 1: any SINGLE Falcon key can then act alone (withdraw with the withdraw key, unlock, move custody, replace keys)".into());
            } else if let Some(now) = threshold_now.filter(|n| threshold < n) {
                out.push(format!("WARNING: this LOWERS the threshold from {now} to {threshold}"));
            }
        }
        _ => {}
    }
    out
}

fn describe_plain(a: &Action) -> String {
    match a {
        Action::Withdraw { stake, recipient, lamports } => {
            format!("Withdraw {lamports} lamports from stake {} to {}", pk(stake), pk(recipient))
        }
        Action::AuthorizeWithdrawer { stake, new_withdrawer } => {
            format!("AuthorizeWithdrawer: stake {} -> new withdraw key {}", pk(stake), pk(new_withdrawer))
        }
        Action::SetLockup { stake, unix_ts, epoch, custodian } => format!(
            "SetLockup on stake {}: unix_ts {unix_ts:?}, epoch {epoch:?}, custodian {}",
            pk(stake),
            custodian.map(|c| pk(&c).to_string()).unwrap_or_else(|| "unchanged".into())
        ),
        Action::ReplaceKey { index, raw_pk } => {
            format!("ReplaceKey: slot {index} -> key {}", crate::state::fingerprint(raw_pk).unwrap_or_else(|_| "invalid".into()))
        }
        Action::SetThreshold { threshold } => format!("SetThreshold {threshold}"),
    }
}

/// The stake whose withdraw key must co-sign, if the action touches one with it.
pub fn withdraw_authority_stake(a: &Action) -> Option<Pubkey> {
    match a {
        Action::Withdraw { stake, .. } | Action::AuthorizeWithdrawer { stake, .. } => Some(pk(stake)),
        _ => None,
    }
}

/// The accounts after the bunker for Execute / ExecuteWithSigs (wire-format table).
pub fn execute_accounts(a: &Action, withdrawer: &Pubkey) -> Vec<AccountMeta> {
    match a {
        Action::Withdraw { stake, recipient, .. } => vec![
            AccountMeta::new(pk(stake), false),
            AccountMeta::new(pk(recipient), false),
            AccountMeta::new_readonly(sysvar::clock::ID, false),
            AccountMeta::new_readonly(sysvar::stake_history::ID, false),
            AccountMeta::new_readonly(*withdrawer, true),
            AccountMeta::new_readonly(stake_program::ID, false),
        ],
        Action::AuthorizeWithdrawer { stake, .. } => vec![
            AccountMeta::new(pk(stake), false),
            AccountMeta::new_readonly(sysvar::clock::ID, false),
            AccountMeta::new_readonly(*withdrawer, true),
            AccountMeta::new_readonly(stake_program::ID, false),
        ],
        Action::SetLockup { stake, .. } => {
            vec![AccountMeta::new(pk(stake), false), AccountMeta::new_readonly(stake_program::ID, false)]
        }
        Action::ReplaceKey { .. } | Action::SetThreshold { .. } => vec![],
    }
}

/// A new withdraw key must be able to sign: a PDA (off the ed25519 curve) never can, so the
/// stake would be stranded. The bunker itself is a PDA, so this also covers it.
pub fn check_new_withdrawer(new_withdrawer: &Pubkey) -> Result<(), String> {
    if !new_withdrawer.is_on_curve() {
        return Err(format!(
            "new withdrawer {new_withdrawer} is off-curve (a PDA such as the bunker): it could never sign, \
             so the stake would be stranded forever"
        ));
    }
    Ok(())
}

/// Lamports sent to the bunker address cannot be recovered (the program has no way to move them).
pub fn check_recipient(recipient: &Pubkey, bunker: &Pubkey, force: bool) -> Result<(), String> {
    if recipient == bunker && !force {
        return Err(format!(
            "recipient {recipient} is the bunker address: lamports sent there are unrecoverable. \
             Pass --force if you really mean it"
        ));
    }
    Ok(())
}

/// Every danger check, on a decoded action. The single place used by `propose` (on what it is
/// about to sign), `approve` and `execute --oneshot` (on what the pending file / one-shot would
/// make the approver sign), so a hostile proposer or a modified CLI elsewhere cannot skip them.
/// `check_custodian` verifies a new custodian as a bunker (trust rule included).
/// Returns the list of problems; empty means nothing dangerous was found.
pub fn danger_problems(
    a: &Action,
    bunker: &Pubkey,
    check_custodian: &dyn Fn(&Pubkey) -> Result<(), String>,
) -> Vec<String> {
    let mut out = Vec::new();
    match a {
        Action::Withdraw { recipient, .. } => {
            if let Err(e) = check_recipient(&pk(recipient), bunker, false) {
                out.push(e);
            }
        }
        Action::AuthorizeWithdrawer { new_withdrawer, .. } => {
            if let Err(e) = check_new_withdrawer(&pk(new_withdrawer)) {
                out.push(e);
            }
        }
        Action::SetLockup { custodian: Some(c), .. } => {
            if let Err(e) = check_custodian(&pk(c)) {
                out.push(format!("new custodian {}: {e}", pk(c)));
            }
        }
        _ => {}
    }
    out
}

/// With `force`, problems are printed as warnings and allowed; without it they refuse.
pub fn enforce(problems: Vec<String>, force: bool) -> Result<(), String> {
    if problems.is_empty() {
        return Ok(());
    }
    if force {
        for p in &problems {
            eprintln!("WARNING (--force): {p}");
        }
        return Ok(());
    }
    Err(format!("refusing a dangerous action:\n  - {}\n(pass --force to override)", problems.join("\n  - ")))
}

#[cfg(test)]
mod warn_tests {
    use super::*;

    fn lockup(ts: Option<i64>, ep: Option<u64>, c: Option<[u8; 32]>) -> Action {
        Action::SetLockup { stake: [1; 32], unix_ts: ts, epoch: ep, custodian: c }
    }

    #[test]
    fn unlock_and_shortening_are_flagged_also_with_a_custodian_change() {
        let d = describe(&lockup(Some(0), Some(0), None));
        assert!(d.contains("!! WARNING: this ENDS the lockup") && d.contains("withdraw key ALONE"), "{d}");
        // the dangerous combination: unlock hidden inside a custodian migration
        let d = describe(&lockup(Some(0), Some(0), Some([7; 32])));
        assert!(d.contains("ENDS the lockup") && d.contains("moves the custodian"), "{d}");
        let d = describe(&lockup(Some(1_900_000_000), None, None));
        assert!(d.contains("SHORTENS the lockup"), "{d}");
        let d = describe(&lockup(None, Some(500), Some([7; 32])));
        assert!(d.contains("SHORTENS the lockup"), "{d}");
        // a plain migration (lockup untouched) or keeping MAX is not flagged
        assert!(!describe(&lockup(None, None, Some([7; 32]))).contains("!!"));
        assert!(!describe(&lockup(Some(i64::MAX), Some(u64::MAX), None)).contains("!!"));
    }

    #[test]
    fn threshold_one_and_lowering_are_flagged() {
        let t = |n| Action::SetThreshold { threshold: n };
        assert!(describe(&t(1)).contains("!! WARNING: threshold 1: any SINGLE Falcon key"));
        assert!(warnings(&t(2), Some(3)).iter().any(|w| w.contains("LOWERS the threshold from 3 to 2")));
        assert!(warnings(&t(2), Some(2)).is_empty());
        assert!(warnings(&t(3), Some(2)).is_empty());
        assert!(!describe(&t(2)).contains("!!"));
        // with the current threshold known, the description itself carries the warning
        assert!(describe_at(&t(2), Some(3)).contains("!! WARNING: this LOWERS the threshold from 3 to 2"));
        assert!(!describe_at(&t(3), Some(2)).contains("!!"));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pda_and_bunker_are_rejected_as_withdrawer_but_a_keypair_is_fine() {
        let (pda, _) = Pubkey::find_program_address(&[b"x"], &Pubkey::new_unique());
        assert!(check_new_withdrawer(&pda).unwrap_err().contains("off-curve"));
        let (bunker, _) = crate::tx::bunker_pda(&Pubkey::new_unique(), &Pubkey::new_unique(), &[0; 32]);
        assert!(check_new_withdrawer(&bunker).is_err());
        let kp = solana_keypair::Keypair::new();
        assert!(check_new_withdrawer(&solana_signer::Signer::pubkey(&kp)).is_ok());
    }

    #[test]
    fn recipient_bunker_needs_force() {
        let b = Pubkey::new_unique();
        assert!(check_recipient(&b, &b, false).unwrap_err().contains("--force"));
        assert!(check_recipient(&b, &b, true).is_ok());
        assert!(check_recipient(&Pubkey::new_unique(), &b, false).is_ok());
    }

    #[test]
    fn account_lists_match_the_wire_table() {
        let (s, r, w) = (Pubkey::new_unique(), Pubkey::new_unique(), Pubkey::new_unique());
        let wd = Action::Withdraw { stake: s.to_bytes(), recipient: r.to_bytes(), lamports: 1 };
        let a = execute_accounts(&wd, &w);
        assert_eq!(a.len(), 6);
        assert!(a[0].is_writable && a[1].is_writable && a[4].is_signer && a[4].pubkey == w);
        let au = Action::AuthorizeWithdrawer { stake: s.to_bytes(), new_withdrawer: r.to_bytes() };
        assert_eq!(execute_accounts(&au, &w).len(), 4);
        let sl = Action::SetLockup { stake: s.to_bytes(), unix_ts: None, epoch: None, custodian: None };
        assert_eq!(execute_accounts(&sl, &w).len(), 2);
        assert!(execute_accounts(&Action::SetThreshold { threshold: 1 }, &w).is_empty());
        assert_eq!(withdraw_authority_stake(&wd), Some(s));
        assert_eq!(withdraw_authority_stake(&sl), None);
    }

    #[test]
    fn danger_checks_run_on_decoded_bytes() {
        let bunker = Pubkey::new_unique();
        let (pda, _) = Pubkey::find_program_address(&[b"x"], &Pubkey::new_unique());
        let ok_custodian = |_: &Pubkey| Ok(());
        let bad_custodian = |_: &Pubkey| Err("not trusted".to_string());
        let roundtrip = |a: Action| Action::decode(&crate::pending::encode(&a)).unwrap();
        let w = |to: Pubkey| roundtrip(Action::Withdraw { stake: [1; 32], recipient: to.to_bytes(), lamports: 1 });
        assert_eq!(danger_problems(&w(bunker), &bunker, &ok_custodian).len(), 1);
        assert!(danger_problems(&w(Pubkey::new_unique()), &bunker, &ok_custodian).is_empty());
        let au = |n: Pubkey| roundtrip(Action::AuthorizeWithdrawer { stake: [1; 32], new_withdrawer: n.to_bytes() });
        assert_eq!(danger_problems(&au(pda), &bunker, &ok_custodian).len(), 1);
        assert!(danger_problems(&au(solana_signer::Signer::pubkey(&solana_keypair::Keypair::new())), &bunker, &ok_custodian).is_empty());
        let sl = |c: Option<Pubkey>| roundtrip(Action::SetLockup { stake: [1; 32], unix_ts: None, epoch: None, custodian: c.map(|c| c.to_bytes()) });
        let c = Pubkey::new_unique();
        assert!(danger_problems(&sl(Some(c)), &bunker, &ok_custodian).is_empty());
        let p = danger_problems(&sl(Some(c)), &bunker, &bad_custodian);
        assert!(p.len() == 1 && p[0].contains("not trusted"), "{p:?}");
        assert!(danger_problems(&sl(None), &bunker, &bad_custodian).is_empty());
        assert!(danger_problems(&Action::SetThreshold { threshold: 1 }, &bunker, &bad_custodian).is_empty());
    }

    #[test]
    fn enforce_needs_force() {
        assert!(enforce(vec![], false).is_ok());
        let e = enforce(vec!["bad".into()], false).unwrap_err();
        assert!(e.contains("bad") && e.contains("--force"));
        assert!(enforce(vec!["bad".into()], true).is_ok());
    }
}
