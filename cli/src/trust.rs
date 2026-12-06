//! Who we are willing to hand a stake to (or approve for), and the confirmation prompt.

use crate::falcon_keys::PK_LEN;
use crate::state::{fingerprint_prepared, verify_bunker, BunkerState};
use solana_pubkey::Pubkey;
use std::io::{BufRead, Write};

/// The devnet-deployed bunker program (see docs/DEMO.md). Unaudited, devnet only.
/// Any other program id (from `--program-id` / BUNKER_PROGRAM_ID) is treated as a custom
/// program: a malicious program with the same account layout would pass every layout check.
pub const DEFAULT_PROGRAM_ID: Pubkey = Pubkey::from_str_const("9e8LwVFWLR71rLi1yBCRnfiKHAZap9H4AfSLVkhn9ANC");

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum Basis {
    /// `--expect-key` files matched the stored keys.
    ExpectedKeys,
    /// The stored initializer is the current keypair: a bunker we created.
    OwnBunker,
    /// The user passed `--i-trust-this-bunker`.
    Flag,
}

#[derive(Clone, Copy)]
pub struct Trust<'a> {
    pub payer: &'a Pubkey,
    /// `--expect-key` was given AND `verify_bunker` already matched it.
    pub expected_keys_matched: bool,
    /// `--i-trust-this-bunker`
    pub trust_flag: bool,
    /// the program id differs from `DEFAULT_PROGRAM_ID`
    pub custom_program: bool,
    /// `--custom-program`
    pub custom_program_flag: bool,
}

pub fn key_lines(s: &BunkerState) -> String {
    (0..s.key_count as usize)
        .map(|i| format!("    key {i}: {}", fingerprint_prepared(&s.keys[i])))
        .collect::<Vec<_>>()
        .join("\n")
}

/// The one decision function. A structurally valid bunker is NOT enough: it may be a phisher's.
pub fn decide(s: &BunkerState, address: &Pubkey, t: &Trust) -> Result<Basis, String> {
    if t.custom_program && !(t.custom_program_flag || t.trust_flag) {
        return Err(format!(
            "the program id is not the built-in one ({DEFAULT_PROGRAM_ID}); a different program with the same \
             layout could do anything with your stake. Pass --custom-program (or --i-trust-this-bunker) if you \
             deployed or audited that program"
        ));
    }
    if t.expected_keys_matched {
        return Ok(Basis::ExpectedKeys);
    }
    if s.initializer == *t.payer {
        return Ok(Basis::OwnBunker);
    }
    if t.trust_flag {
        return Ok(Basis::Flag);
    }
    Err(format!(
        "refusing to trust bunker {address}: it was created by {} (not you) and no --expect-key was given.\n\
         Its stored keys are:\n{}\n\
         Compare these fingerprints with the ones `bunker keygen` printed for the keys you expect, then pass \
         --expect-key <pub file> for each, or --i-trust-this-bunker if you have checked them another way. \
         A bunker handed to you by someone else can freeze your stake forever.",
        s.initializer,
        key_lines(s)
    ))
}

/// Why a custodian / bunker target was refused. Only `NotABunker` may be overridden with `--force`.
#[derive(Debug, PartialEq, Eq)]
pub enum Refusal {
    /// Not a structurally valid bunker (a wallet, a multisig, another program's account ...).
    NotABunker(String),
    /// A structurally valid bunker that fails the trust decision (or the expected keys): `--force`
    /// must not downgrade this; it needs `--expect-key`, `--i-trust-this-bunker`, or being the initializer.
    Untrusted(String),
    /// The account could not be read (RPC / network error). Nothing is known about it, so this
    /// is hard too: otherwise a flaky or hostile RPC would turn a bunker into a `--force`-able target.
    Unreadable(String),
}

impl Refusal {
    pub fn message(&self) -> &str {
        match self {
            Refusal::NotABunker(m) | Refusal::Untrusted(m) | Refusal::Unreadable(m) => m,
        }
    }

    /// Whether `--force` may override this refusal (only "not a bunker at all").
    pub fn overridable(&self) -> bool {
        matches!(self, Refusal::NotABunker(_))
    }
}

/// `classify` on the result of reading `address` over RPC: `Ok(None)` means the account does
/// not exist, `Err` that the read itself failed (a hard `Unreadable` refusal).
pub fn classify_read(
    program_id: &Pubkey,
    address: &Pubkey,
    read: Result<Option<(Pubkey, Vec<u8>)>, String>,
    expected: &[[u8; PK_LEN]],
    t: &Trust,
) -> Result<(BunkerState, Basis), Refusal> {
    let account = read.map_err(|e| {
        Refusal::Unreadable(format!("{e}
(--force does not override this: retry when the RPC answers)"))
    })?;
    classify(program_id, address, account.as_ref().map(|(o, d)| (o, d.as_slice())), expected, t)
}

/// Structure check, then expected-key match, then the trust decision, keeping "not a bunker"
/// (soft) apart from "a bunker we do not trust" (hard).
pub fn classify(
    program_id: &Pubkey,
    address: &Pubkey,
    account: Option<(&Pubkey, &[u8])>,
    expected: &[[u8; PK_LEN]],
    t: &Trust,
) -> Result<(BunkerState, Basis), Refusal> {
    let s = match verify_bunker(program_id, address, account, &[]) {
        Ok(s) => s,
        Err(m) => {
            // Owned by the bunker program and shaped like a bunker (un-finalized, squatted address,
            // bad threshold ...): it IS a bunker-like account, just not a usable one. Hard refusal,
            // otherwise an un-finalized bunker would let `--force` through and change keys later.
            let bunker_like = matches!(account, Some((o, d)) if o == program_id && BunkerState::decode(d).is_ok());
            return Err(if bunker_like {
                Refusal::Untrusted(format!("{m}
(--force does not override this)"))
            } else {
                Refusal::NotABunker(m)
            });
        }
    };
    if !expected.is_empty() {
        verify_bunker(program_id, address, account, expected).map_err(Refusal::Untrusted)?;
    }
    let t = Trust { expected_keys_matched: !expected.is_empty(), ..*t };
    let basis = decide(&s, address, &t).map_err(|m| {
        Refusal::Untrusted(format!("{m}
(--force does not override this: use --expect-key or --i-trust-this-bunker)"))
    })?;
    Ok((s, basis))
}

/// Non-interactive use must say `--yes`; refuse before doing anything else.
pub fn require_tty_or_yes(yes: bool, stdin_is_tty: bool) -> Result<(), String> {
    if yes || stdin_is_tty {
        Ok(())
    } else {
        Err("stdin is not a terminal, so I cannot ask for confirmation; pass --yes to sign non-interactively".into())
    }
}

/// Asks `prompt` and returns true only for `y`/`yes` (default no).
pub fn ask(input: &mut impl BufRead, out: &mut impl Write, prompt: &str) -> Result<bool, String> {
    write!(out, "{prompt} [y/N] ").map_err(|e| e.to_string())?;
    out.flush().map_err(|e| e.to_string())?;
    let mut line = String::new();
    input.read_line(&mut line).map_err(|e| e.to_string())?;
    Ok(matches!(line.trim().to_ascii_lowercase().as_str(), "y" | "yes"))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn state(initializer: Pubkey) -> BunkerState {
        let mut d = vec![0u8; crate::state::LEN];
        d[0] = 1;
        d[8..40].copy_from_slice(initializer.as_ref());
        d[4] = 2;
        BunkerState::decode(&d).unwrap()
    }

    fn t<'a>(payer: &'a Pubkey) -> Trust<'a> {
        Trust { payer, expected_keys_matched: false, trust_flag: false, custom_program: false, custom_program_flag: false }
    }

    #[test]
    fn every_branch_of_the_decision() {
        let me = Pubkey::new_unique();
        let other = Pubkey::new_unique();
        let addr = Pubkey::new_unique();
        // (c) nothing in our favour: refused, message names the initializer and prints key fingerprints
        let e = decide(&state(other), &addr, &t(&me)).unwrap_err();
        assert!(e.contains("refusing to trust") && e.contains(&other.to_string()), "{e}");
        assert!(e.contains("key 0: ") && e.contains("key 1: ") && !e.contains("key 2: "), "{e}");
        assert!(e.contains("--expect-key") && e.contains("--i-trust-this-bunker"));
        // (a) expected keys
        let a = Trust { expected_keys_matched: true, ..t(&me) };
        assert_eq!(decide(&state(other), &addr, &a), Ok(Basis::ExpectedKeys));
        // (b) own bunker
        assert_eq!(decide(&state(me), &addr, &t(&me)), Ok(Basis::OwnBunker));
        // (c) explicit flag
        let f = Trust { trust_flag: true, ..t(&me) };
        assert_eq!(decide(&state(other), &addr, &f), Ok(Basis::Flag));
    }

    #[test]
    fn custom_program_needs_its_own_acknowledgement() {
        let me = Pubkey::new_unique();
        let addr = Pubkey::new_unique();
        let own = state(me);
        let base = Trust { custom_program: true, ..t(&me) };
        // even a bunker we created, even with matching keys, is refused on an unacknowledged program
        assert!(decide(&own, &addr, &base).unwrap_err().contains("not the built-in one"));
        let both = Trust { expected_keys_matched: true, ..base };
        assert!(decide(&own, &addr, &both).is_err());
        let ack = Trust { custom_program: true, custom_program_flag: true, ..t(&me) };
        assert_eq!(decide(&own, &addr, &ack), Ok(Basis::OwnBunker));
        // the acknowledgement does not replace the bunker check
        assert!(decide(&state(Pubkey::new_unique()), &addr, &ack).is_err());
        // --i-trust-this-bunker acknowledges both
        let trust = Trust { custom_program: true, trust_flag: true, ..t(&me) };
        assert_eq!(decide(&state(Pubkey::new_unique()), &addr, &trust), Ok(Basis::Flag));
    }

    #[test]
    fn default_program_id_is_not_the_placeholder() {
        let b = DEFAULT_PROGRAM_ID.to_bytes();
        assert!(b.iter().any(|x| *x != b[0]), "DEFAULT_PROGRAM_ID is all-equal bytes (placeholder?)");
        assert_ne!(DEFAULT_PROGRAM_ID, Pubkey::default());
    }

    #[test]
    fn force_cannot_downgrade_an_untrusted_bunker() {
        use crate::state::tests::fixture;
        let f = fixture(true, 2);
        let acct = Some((&f.program, f.data.as_slice()));
        let me = Pubkey::new_unique(); // not the initializer
        let base = t(&me);
        // structurally valid bunker, not ours, no expected keys: HARD refusal
        match classify(&f.program, &f.addr, acct, &[], &base) {
            Err(Refusal::Untrusted(m)) => assert!(m.contains("--force does not override"), "{m}"),
            other => panic!("{other:?}"),
        }
        // expected keys that do not match: also hard
        let stranger = [crate::falcon_keys::FalconKey::generate().pk, f.raws[1], f.raws[2]];
        assert!(matches!(classify(&f.program, &f.addr, acct, &stranger, &base), Err(Refusal::Untrusted(_))));
        // trusted by flag or expected keys: ok
        assert!(classify(&f.program, &f.addr, acct, &[], &Trust { trust_flag: true, ..base }).is_ok());
        assert!(classify(&f.program, &f.addr, acct, &f.raws, &base).is_ok());
    }

    #[test]
    fn non_bunker_target_is_the_only_soft_refusal() {
        use crate::state::tests::fixture;
        let f = fixture(true, 2);
        let me = Pubkey::new_unique();
        // no such account, wrong owner, junk data: soft (--force may override). A squatted address
        // (bunker bytes at the wrong address) is hard: see bunker_like_but_unusable_accounts_are_hard_refusals
        assert!(matches!(classify(&f.program, &f.addr, None, &[], &t(&me)), Err(Refusal::NotABunker(_))));
        let other = Pubkey::new_unique();
        assert!(matches!(classify(&f.program, &f.addr, Some((&other, &f.data)), &[], &t(&me)), Err(Refusal::NotABunker(_))));
        assert!(matches!(classify(&f.program, &f.addr, Some((&f.program, &f.data[..10])), &[], &t(&me)), Err(Refusal::NotABunker(_))));
    }

    #[test]
    fn rpc_read_errors_are_hard_refusals() {
        use crate::state::tests::fixture;
        let f = fixture(true, 2);
        let me = Pubkey::new_unique();
        // the read failed: we know nothing about the account, so --force must not pass it
        let r = classify_read(&f.program, &f.addr, Err("rpc: cannot read x: timed out".into()), &[], &t(&me));
        match r {
            Err(Refusal::Unreadable(m)) => assert!(m.contains("timed out") && m.contains("--force does not override"), "{m}"),
            other => panic!("{other:?}"),
        }
        assert!(!Refusal::Unreadable(String::new()).overridable());
        assert!(!Refusal::Untrusted(String::new()).overridable());
        assert!(Refusal::NotABunker(String::new()).overridable());
        // a successful read goes through the normal classification
        assert!(matches!(classify_read(&f.program, &f.addr, Ok(None), &[], &t(&me)), Err(Refusal::NotABunker(_))));
        let ok = Ok(Some((f.program, f.data.clone())));
        assert!(classify_read(&f.program, &f.addr, ok, &f.raws, &t(&me)).is_ok());
    }

    #[test]
    fn bunker_like_but_unusable_accounts_are_hard_refusals() {
        use crate::state::tests::fixture;
        let me = Pubkey::new_unique();
        // un-finalized bunker of the program: its initializer can still change keys -> hard
        let u = fixture(false, 2);
        match classify(&u.program, &u.addr, Some((&u.program, &u.data)), &[], &t(&me)) {
            Err(Refusal::Untrusted(m)) => assert!(m.contains("not finalized") && m.contains("--force does not override"), "{m}"),
            other => panic!("{other:?}"),
        }
        // even if it is our own and trusted by flag
        let own = Trust { trust_flag: true, ..t(&me) };
        assert!(matches!(classify(&u.program, &u.addr, Some((&u.program, &u.data)), &[], &own), Err(Refusal::Untrusted(_))));
        // squatted address (right bytes, wrong address), invalid threshold: hard as well
        let f = fixture(true, 2);
        assert!(matches!(
            classify(&f.program, &Pubkey::new_unique(), Some((&f.program, &f.data)), &[], &t(&me)),
            Err(Refusal::Untrusted(_))
        ));
        let bad = fixture(true, 4);
        assert!(matches!(classify(&bad.program, &bad.addr, Some((&bad.program, &bad.data)), &[], &t(&me)), Err(Refusal::Untrusted(_))));
    }

    #[test]
    fn confirmation_rules() {
        assert!(require_tty_or_yes(true, false).is_ok());
        assert!(require_tty_or_yes(false, true).is_ok());
        assert!(require_tty_or_yes(false, false).unwrap_err().contains("--yes"));
        for (input, want) in [("y\n", true), ("YES\n", true), ("n\n", false), ("\n", false), ("", false), ("yep\n", false)] {
            let mut out = Vec::new();
            assert_eq!(ask(&mut input.as_bytes(), &mut out, "go?").unwrap(), want, "{input:?}");
        }
    }
}
