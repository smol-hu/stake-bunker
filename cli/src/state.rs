//! Read-only decoder for the on-chain Bunker account (`program/src/state.rs`, LEN 3192) and
//! the checks the CLI makes before trusting a bunker address.
//!
//! The program crate cannot be depended on here without pulling in its entrypoint, so the
//! layout is repeated and pinned against the program's own `Bunker` in the tests below.

use crate::falcon_keys::PK_LEN;
use solana_pubkey::Pubkey;

pub const LEN: usize = 3192;
pub const DISCRIMINATOR: u8 = 1;
pub const MAX_KEYS: usize = 3;
pub const PREPARED_KEY_LEN: usize = 1024;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BunkerState {
    pub bump: u8,
    pub finalized: bool,
    pub threshold: u8,
    pub key_count: u8,
    pub key_present: u8,
    pub pending: bool,
    pub approvals: u8,
    pub initializer: Pubkey,
    pub bunker_id: [u8; 32],
    pub nonce: u64,
    pub pending_hash: [u8; 32],
    pub keys: [[u8; PREPARED_KEY_LEN]; MAX_KEYS],
    pub proposal_nonce: u64,
}

impl BunkerState {
    pub fn decode(d: &[u8]) -> Result<BunkerState, String> {
        if d.len() != LEN || d[0] != DISCRIMINATOR {
            return Err(format!(
                "account data is {} bytes with tag {}, not a bunker ({LEN} bytes, tag {DISCRIMINATOR})",
                d.len(),
                d.first().copied().unwrap_or(0)
            ));
        }
        let u64_at = |o: usize| u64::from_le_bytes(d[o..o + 8].try_into().unwrap());
        let mut keys = [[0u8; PREPARED_KEY_LEN]; MAX_KEYS];
        for (i, k) in keys.iter_mut().enumerate() {
            k.copy_from_slice(&d[112 + i * PREPARED_KEY_LEN..112 + (i + 1) * PREPARED_KEY_LEN]);
        }
        Ok(BunkerState {
            bump: d[1],
            finalized: d[2] == 1,
            threshold: d[3],
            key_count: d[4],
            key_present: d[5],
            pending: d[6] == 1,
            approvals: d[7],
            initializer: Pubkey::new_from_array(d[8..40].try_into().unwrap()),
            bunker_id: d[40..72].try_into().unwrap(),
            nonce: u64_at(72),
            pending_hash: d[80..112].try_into().unwrap(),
            keys,
            proposal_nonce: u64_at(3184),
        })
    }

    pub fn has_key(&self, i: usize) -> bool {
        i < MAX_KEYS && self.key_present & (1 << i) != 0
    }

    pub fn approval_count(&self) -> u32 {
        self.approvals.count_ones()
    }

    /// A Propose for `hash` would replace a pending proposal that already has `threshold`
    /// approvals. Replacing does NOT cancel it: its signatures are public (in the Propose and
    /// Approve transactions) and stay valid until the next execution, so anyone can still execute
    /// it with them. The CLI warns loudly and asks before doing this.
    pub fn replaces_approved_proposal(&self, hash: &[u8; 32]) -> bool {
        self.pending && self.pending_hash != *hash && self.approval_count() >= self.threshold as u32
    }

    /// Slot holding the key whose raw form is `raw`, if any.
    pub fn key_index_of(&self, raw: &[u8; PK_LEN]) -> Result<Option<usize>, String> {
        let prepared = prepare_key(raw)?;
        Ok((0..MAX_KEYS).find(|&i| self.has_key(i) && self.keys[i] == prepared))
    }

    /// The PDA this account must live at, from the stored initializer, id and bump.
    pub fn expected_address(&self, program_id: &Pubkey) -> Option<Pubkey> {
        Pubkey::create_program_address(
            &[b"bunker", self.initializer.as_ref(), &self.bunker_id, &[self.bump]],
            program_id,
        )
        .ok()
    }
}

/// The 1024-byte prepared form the program stores for a raw key (same code path as AddKey).
pub fn prepare_key(raw: &[u8; PK_LEN]) -> Result<[u8; PREPARED_KEY_LEN], String> {
    let pk = solana_falcon512::Falcon512Pubkey::<false>::try_from_slice(raw)
        .map_err(|_| "not a valid Falcon-512 public key".to_string())?;
    let prepared = pk.try_prepare_pubkey().map_err(|_| "not a valid Falcon-512 public key".to_string())?;
    Ok(*prepared.as_bytes())
}

/// Off-chain check of a signature against a stored (prepared) key with the same verifier
/// crate the program uses, so a bad collected signature is caught before paying for a tx.
pub fn verify_prepared(prepared: &[u8; PREPARED_KEY_LEN], msg: &[u8], sig: &[u8; 666]) -> bool {
    match solana_falcon512::Falcon512PreparedPubkey::<false>::try_from_slice(prepared) {
        Ok(pk) => solana_falcon512::Falcon512Signature::from_ref(sig).verify_with_prepared(msg, pk),
        Err(_) => false,
    }
}

/// Short identifier of a key, printed by `keygen` and `status` so keys can be compared by eye:
/// first 8 bytes of sha256 over the prepared key.
pub fn fingerprint_prepared(prepared: &[u8; PREPARED_KEY_LEN]) -> String {
    crate::hex(&stake_bunker_core::action_hash(prepared)[..8])
}

pub fn fingerprint(raw: &[u8; PK_LEN]) -> Result<String, String> {
    Ok(fingerprint_prepared(&prepare_key(raw)?))
}

/// Everything `lock-stake` (and `migrate-custodian`) must establish before pointing a stake at
/// `address`. `owner`/`data` come from the fetched account (`None` = no such account).
/// If `expected` is non-empty, the stored keys must be exactly that set.
pub fn verify_bunker(
    program_id: &Pubkey,
    address: &Pubkey,
    account: Option<(&Pubkey, &[u8])>,
    expected: &[[u8; PK_LEN]],
) -> Result<BunkerState, String> {
    let Some((owner, data)) = account else {
        return Err(format!("{address} is not a bunker: no such account"));
    };
    if owner != program_id {
        return Err(format!(
            "{address} is not owned by the bunker program {program_id} (owner {owner}); refusing to trust it"
        ));
    }
    let s = BunkerState::decode(data).map_err(|e| format!("{address} is not a bunker: {e}"))?;
    if !s.finalized {
        return Err(format!("bunker {address} is not finalized: its initializer can still change the keys"));
    }
    if s.expected_address(program_id).as_ref() != Some(address) {
        return Err(format!(
            "bunker {address} does not re-derive from its stored initializer, id and bump; refusing to trust it"
        ));
    }
    if s.key_count == 0 || s.key_count as usize > MAX_KEYS || s.threshold == 0 || s.threshold > s.key_count {
        return Err(format!("bunker {address} has an invalid threshold {} of {} keys", s.threshold, s.key_count));
    }
    let all = (1u16 << s.key_count) as u8 - 1;
    if s.key_present & all != all {
        return Err(format!("bunker {address} is missing keys (present bitmap {:#05b})", s.key_present));
    }
    if !expected.is_empty() {
        if expected.len() != s.key_count as usize {
            return Err(format!(
                "stored keys do not match the expected ones: the bunker has {} keys, {} were given",
                s.key_count,
                expected.len()
            ));
        }
        let mut used = [false; MAX_KEYS];
        for (n, raw) in expected.iter().enumerate() {
            let slot = s
                .key_index_of(raw)?
                .filter(|i| !used[*i])
                .ok_or_else(|| format!("stored keys do not match the expected ones: expected key #{} ({}) is not in bunker {address}", n + 1, fingerprint(raw).unwrap_or_default()))?;
            used[slot] = true;
        }
    }
    Ok(s)
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use stake_bunker_program::state::Bunker;

    /// Builds account data through the PROGRAM's own `Bunker` type, so a layout change in
    /// the program breaks this test.
    fn program_bytes(f: impl FnOnce(&mut Bunker)) -> Vec<u8> {
        let mut d = vec![0u8; Bunker::LEN];
        d[0] = stake_bunker_program::state::DISCRIMINATOR;
        f(Bunker::from_bytes_mut(&mut d).unwrap());
        d
    }

    #[test]
    fn decoder_is_pinned_to_the_program_layout() {
        assert_eq!(LEN, Bunker::LEN);
        assert_eq!(MAX_KEYS, stake_bunker_program::state::MAX_KEYS);
        assert_eq!(PREPARED_KEY_LEN, stake_bunker_program::state::PREPARED_KEY_LEN);
        assert_eq!(DISCRIMINATOR, stake_bunker_program::state::DISCRIMINATOR);
        let d = program_bytes(|b| {
            b.bump = 254;
            b.finalized = 1;
            b.threshold = 2;
            b.key_count = 3;
            b.key_present = 0b111;
            b.pending = 1;
            b.approvals = 0b101;
            b.initializer = [3; 32];
            b.bunker_id = [4; 32];
            b.set_nonce(0x0102_0304_0506_0708);
            b.pending_hash = [5; 32];
            b.keys[0] = [10; 1024];
            b.keys[1] = [11; 1024];
            b.keys[2] = [12; 1024];
            b.set_proposal_nonce(0x1112_1314_1516_1718);
        });
        let s = BunkerState::decode(&d).unwrap();
        assert_eq!((s.bump, s.finalized, s.threshold, s.key_count), (254, true, 2, 3));
        assert_eq!((s.key_present, s.pending, s.approvals), (0b111, true, 0b101));
        assert_eq!(s.initializer, Pubkey::new_from_array([3; 32]));
        assert_eq!((s.bunker_id, s.pending_hash), ([4; 32], [5; 32]));
        assert_eq!((s.nonce, s.proposal_nonce), (0x0102_0304_0506_0708, 0x1112_1314_1516_1718));
        assert_eq!((s.keys[0][0], s.keys[1][0], s.keys[2][1023]), (10, 11, 12));
        assert_eq!(s.approval_count(), 2);
        assert!(BunkerState::decode(&d[..LEN - 1]).is_err());
        let mut wrong_tag = d.clone();
        wrong_tag[0] = 2;
        assert!(BunkerState::decode(&wrong_tag).is_err());
    }

    #[test]
    fn expected_address_matches_program_derivation() {
        let program = Pubkey::new_unique();
        let init = Pubkey::new_unique();
        let id = [9u8; 32];
        let (addr, bump) = crate::tx::bunker_pda(&program, &init, &id);
        let d = program_bytes(|b| {
            b.bump = bump;
            b.initializer = init.to_bytes();
            b.bunker_id = id;
        });
        let s = BunkerState::decode(&d).unwrap();
        assert_eq!(s.expected_address(&program), Some(addr));
        let pa = stake_bunker_program::state::Bunker::from_bytes(&d)
            .unwrap()
            .expected_address(&program.to_bytes().into());
        assert_eq!(pa.to_bytes(), addr.to_bytes());
    }

    pub(crate) struct Fx {
        pub(crate) program: Pubkey,
        pub(crate) addr: Pubkey,
        pub(crate) raws: Vec<[u8; PK_LEN]>,
        pub(crate) data: Vec<u8>,
    }

    pub(crate) fn fixture(finalized: bool, threshold: u8) -> Fx {
        let program = Pubkey::new_unique();
        let init = Pubkey::new_unique();
        let id = [1u8; 32];
        let (addr, bump) = crate::tx::bunker_pda(&program, &init, &id);
        let raws: Vec<[u8; PK_LEN]> = (0..3).map(|_| crate::falcon_keys::FalconKey::generate().pk).collect();
        let data = program_bytes(|b| {
            b.bump = bump;
            b.initializer = init.to_bytes();
            b.bunker_id = id;
            b.finalized = finalized as u8;
            b.threshold = threshold;
            b.key_count = 3;
            b.key_present = 0b111;
            for (i, r) in raws.iter().enumerate() {
                b.keys[i] = prepare_key(r).unwrap();
            }
        });
        Fx { program, addr, raws, data }
    }

    #[test]
    fn verification_accepts_a_good_bunker_and_matching_keys() {
        let f = fixture(true, 2);
        let acct = Some((&f.program, f.data.as_slice()));
        assert!(verify_bunker(&f.program, &f.addr, acct, &[]).is_ok());
        let shuffled = [f.raws[2], f.raws[0], f.raws[1]];
        assert!(verify_bunker(&f.program, &f.addr, acct, &shuffled).is_ok());
    }

    #[test]
    fn verification_refuses_everything_else() {
        let f = fixture(true, 2);
        let acct = Some((&f.program, f.data.as_slice()));
        let err = |r: Result<BunkerState, String>| r.unwrap_err();
        assert!(err(verify_bunker(&f.program, &f.addr, None, &[])).contains("no such account"));
        let other = Pubkey::new_unique();
        assert!(err(verify_bunker(&f.program, &f.addr, Some((&other, &f.data)), &[])).contains("not owned by the bunker program"));
        assert!(err(verify_bunker(&f.program, &f.addr, Some((&f.program, &f.data[..100])), &[])).contains("not a bunker"));
        let unfinal = fixture(false, 2);
        assert!(err(verify_bunker(&unfinal.program, &unfinal.addr, Some((&unfinal.program, &unfinal.data)), &[])).contains("not finalized"));
        // squatter: right bytes, wrong address
        assert!(err(verify_bunker(&f.program, &Pubkey::new_unique(), acct, &[])).contains("re-derive"));
        // threshold 0 or above key_count
        for t in [0u8, 4] {
            let bad = fixture(true, t);
            assert!(err(verify_bunker(&bad.program, &bad.addr, Some((&bad.program, &bad.data)), &[])).contains("threshold"));
        }
        // missing key slot
        let mut d = f.data.clone();
        d[5] = 0b011;
        assert!(err(verify_bunker(&f.program, &f.addr, Some((&f.program, &d)), &[])).contains("missing keys"));
        // expected keys that differ, or the wrong count, or a repeated key
        let stranger = crate::falcon_keys::FalconKey::generate().pk;
        let wrong = [stranger, f.raws[1], f.raws[2]];
        assert!(err(verify_bunker(&f.program, &f.addr, acct, &wrong)).contains("do not match"));
        assert!(err(verify_bunker(&f.program, &f.addr, acct, &f.raws[..2])).contains("do not match"));
        let dup = [f.raws[0], f.raws[0], f.raws[1]];
        assert!(err(verify_bunker(&f.program, &f.addr, acct, &dup)).contains("do not match"));
    }

    #[test]
    fn replacing_a_quorum_approved_proposal_is_detected() {
        let st = |threshold: u8, pending: bool, approvals: u8| {
            BunkerState::decode(&program_bytes(|b| {
                b.threshold = threshold;
                b.key_count = 3;
                b.pending = pending as u8;
                b.approvals = approvals;
                b.pending_hash = [5; 32];
            }))
            .unwrap()
        };
        let other = [6u8; 32];
        // threshold reached: replacing it is the dangerous case
        assert!(st(2, true, 0b011).replaces_approved_proposal(&other));
        assert!(st(2, true, 0b111).replaces_approved_proposal(&other));
        assert!(st(1, true, 0b100).replaces_approved_proposal(&other));
        // the same hash joins it instead of replacing it
        assert!(!st(2, true, 0b011).replaces_approved_proposal(&[5; 32]));
        // below threshold, or nothing pending: an ordinary replacement / new proposal
        assert!(!st(2, true, 0b001).replaces_approved_proposal(&other));
        assert!(!st(3, true, 0b011).replaces_approved_proposal(&other));
        assert!(!st(2, false, 0b000).replaces_approved_proposal(&other));
    }

    #[test]
    fn prepared_key_matches_what_the_program_stores() {
        // The program stores `Falcon512Pubkey::<false>::try_prepare_pubkey`; AddKey runs the
        // same function, and the localnet test's `--expect-key` run checks it on chain.
        let k = crate::falcon_keys::FalconKey::generate();
        let p = prepare_key(&k.pk).unwrap();
        assert_ne!(p, [0u8; 1024]);
        assert_eq!(fingerprint(&k.pk).unwrap().len(), 16);
    }
}
