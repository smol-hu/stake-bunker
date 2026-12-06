//! `<bunker>.pending.json`: what `propose` wrote, so other holders and `execute` can show and
//! check it, plus the Falcon signatures collected so far (for a one-shot from several devices).

use crate::{hex, unhex};
use serde::{Deserialize, Serialize};
use stake_bunker_core::{action_hash, Action, MAX_ENCODED_LEN};
use std::path::{Path, PathBuf};

#[derive(Serialize, Deserialize, Debug, PartialEq, Eq, Clone)]
pub struct Pending {
    pub bunker: String,
    pub program_id: String,
    /// Human description (informational only; `action_hex` is the authority).
    pub action: String,
    pub action_hex: String,
    pub action_hash: String,
    /// The bunker nonce every signature in `sigs` is made at. Signatures stay valid until the
    /// next execution moves the bunker's nonce.
    pub nonce: u64,
    /// Collected signatures over `(nonce, action_hash)`, one per key slot (role-less approvals,
    /// usable by Approve, a same-hash Propose, or `execute --oneshot`).
    #[serde(default)]
    pub sigs: Vec<Collected>,
}

#[derive(Serialize, Deserialize, Debug, PartialEq, Eq, Clone)]
pub struct Collected {
    pub key_index: u8,
    /// 666-byte zero-padded Falcon-512 signature, hex
    pub sig: String,
}

pub fn encode(a: &Action) -> Vec<u8> {
    let mut buf = [0u8; MAX_ENCODED_LEN];
    let n = a.encode(&mut buf);
    buf[..n].to_vec()
}

pub fn path_for(bunker: &str) -> PathBuf {
    PathBuf::from(format!("{bunker}.pending.json"))
}

impl Pending {
    pub fn new(bunker: &str, program_id: &str, a: &Action, nonce: u64) -> Pending {
        let bytes = encode(a);
        Pending {
            bunker: bunker.into(),
            program_id: program_id.into(),
            action: crate::actions::describe(a),
            action_hex: hex(&bytes),
            action_hash: hex(&action_hash(&bytes)),
            nonce,
            sigs: Vec::new(),
        }
    }

    pub fn save(&self, path: &Path) -> Result<(), String> {
        let s = serde_json::to_string_pretty(self).map_err(|e| e.to_string())?;
        std::fs::write(path, s + "\n").map_err(|e| format!("write {}: {e}", path.display()))
    }

    pub fn load(path: &Path) -> Result<Pending, String> {
        let s = std::fs::read_to_string(path).map_err(|e| format!("read {}: {e}", path.display()))?;
        serde_json::from_str(&s).map_err(|e| format!("{}: {e}", path.display()))
    }

    /// The raw action bytes, checked against the stored hash.
    pub fn bytes(&self) -> Result<Vec<u8>, String> {
        let b = unhex(&self.action_hex)?;
        if hex(&action_hash(&b)) != self.action_hash {
            return Err("pending file is corrupt: action_hex does not hash to action_hash".into());
        }
        Ok(b)
    }

    pub fn hash(&self) -> Result<[u8; 32], String> {
        Ok(action_hash(&self.bytes()?))
    }

    pub fn action(&self) -> Result<Action, String> {
        Action::decode(&self.bytes()?).map_err(|e| format!("pending action does not decode: {e:?}"))
    }

    /// Add (or replace) the signature of key slot `key_index`.
    pub fn add_sig(&mut self, key_index: u8, sig: &[u8; 666]) {
        self.sigs.retain(|c| c.key_index != key_index);
        self.sigs.push(Collected { key_index, sig: hex(sig) });
        self.sigs.sort_by_key(|c| c.key_index);
    }

    /// The collected signatures, decoded (a malformed entry is an error, not skipped).
    pub fn collected(&self) -> Result<Vec<(u8, [u8; 666])>, String> {
        self.sigs
            .iter()
            .map(|c| {
                let b = unhex(&c.sig)?;
                let sig: [u8; 666] = b
                    .try_into()
                    .map_err(|_| format!("collected signature of key {} is not 666 bytes", c.key_index))?;
                Ok((c.key_index, sig))
            })
            .collect()
    }
}

/// Split collected signatures into the key slots whose signature verifies (`valid`) and those
/// whose signature does not, skipping slot `skip` (the signer's own, about to be replaced).
/// `bunker sign` counts only the first list toward the threshold.
pub fn split_verified(
    collected: &[(u8, [u8; 666])],
    skip: Option<u8>,
    valid: impl Fn(u8, &[u8; 666]) -> bool,
) -> (Vec<u8>, Vec<u8>) {
    let (mut good, mut bad) = (Vec::new(), Vec::new());
    for (i, sig) in collected {
        if Some(*i) == skip {
            continue;
        }
        if valid(*i, sig) {
            good.push(*i);
        } else {
            bad.push(*i);
        }
    }
    (good, bad)
}

/// Choose `threshold` signatures for a one-shot: the collected ones first (each must pass
/// `valid`, otherwise this is an error naming the key, since a bad entry means a corrupt or
/// stale file), then locally made ones for slots not yet covered. Fewer than `threshold`
/// distinct slots is an error.
pub fn gather(
    threshold: usize,
    valid: impl Fn(u8, &[u8; 666]) -> bool,
    collected: &[(u8, [u8; 666])],
    local: &[(u8, [u8; 666])],
) -> Result<Vec<(u8, [u8; 666])>, String> {
    let mut out: Vec<(u8, [u8; 666])> = Vec::new();
    for (i, sig) in collected {
        if !valid(*i, sig) {
            return Err(format!(
                "the collected signature of key {i} does not verify for this bunker, nonce and action \
                 (stale or corrupt pending file); have that holder run `bunker sign` again"
            ));
        }
        if out.len() < threshold && !out.iter().any(|(j, _)| j == i) {
            out.push((*i, *sig));
        }
    }
    for (i, sig) in local {
        if out.len() < threshold && !out.iter().any(|(j, _)| j == i) {
            out.push((*i, *sig));
        }
    }
    if out.len() < threshold {
        let have: Vec<String> = out.iter().map(|(i, _)| i.to_string()).collect();
        return Err(format!(
            "a one-shot needs {threshold} signatures from different keys; have {} (keys [{}]). \
                 Collect more with `bunker sign`, or pass --key files",
            out.len(),
            have.join(", ")
        ));
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn gather_prefers_collected_then_local_and_counts_distinct_slots() {
        let s = |b: u8| [b; 666];
        let ok = |_: u8, _: &[u8; 666]| true;
        // two collected are enough: local keys are not used
        let g = gather(2, ok, &[(0, s(1)), (2, s(2))], &[(1, s(3))]).unwrap();
        assert_eq!(g, vec![(0, s(1)), (2, s(2))]);
        // one collected + one local; a local key for an already covered slot is skipped
        let g = gather(2, ok, &[(1, s(1))], &[(1, s(9)), (2, s(2))]).unwrap();
        assert_eq!(g, vec![(1, s(1)), (2, s(2))]);
        // not enough distinct slots
        let e = gather(2, ok, &[(1, s(1))], &[(1, s(2))]).unwrap_err();
        assert!(e.contains("have 1 (keys [1])") && e.contains("bunker sign"), "{e}");
        // a collected signature that does not verify is an error, not silently dropped
        let bad = |i: u8, _: &[u8; 666]| i != 2;
        let e = gather(2, bad, &[(0, s(1)), (2, s(2))], &[(1, s(3))]).unwrap_err();
        assert!(e.contains("key 2 does not verify"), "{e}");
    }

    #[test]
    fn split_verified_counts_only_signatures_that_verify() {
        let s = |b: u8| [b; 666];
        let valid = |i: u8, _: &[u8; 666]| i != 1;
        let collected = [(0, s(1)), (1, s(2)), (2, s(3))];
        assert_eq!(split_verified(&collected, None, valid), (vec![0, 2], vec![1]));
        // the signer's own slot is skipped (its entry is about to be replaced), valid or not
        assert_eq!(split_verified(&collected, Some(1), valid), (vec![0, 2], vec![]));
        assert_eq!(split_verified(&collected, Some(0), valid), (vec![2], vec![1]));
        assert_eq!(split_verified(&[], Some(0), valid), (vec![], vec![]));
    }

    #[test]
    fn roundtrip_and_tamper_detection() {
        let a = Action::Withdraw { stake: [1; 32], recipient: [2; 32], lamports: 42 };
        let mut p = Pending::new("B", "P", &a, 7);
        p.add_sig(2, &[2u8; 666]);
        p.add_sig(0, &[1u8; 666]);
        p.add_sig(2, &[3u8; 666]); // replaces slot 2
        let dir = crate::fresh_dir("pend");
        let f = dir.join("B.pending.json");
        p.save(&f).unwrap();
        let q = Pending::load(&f).unwrap();
        assert_eq!(p, q);
        assert_eq!(q.action().unwrap(), a);
        assert_eq!(q.nonce, 7);
        assert_eq!(q.collected().unwrap(), vec![(0, [1u8; 666]), (2, [3u8; 666])]);
        let mut bad = q.clone();
        bad.sigs[0].sig = "00".into();
        assert!(bad.collected().is_err());
        assert_eq!(q.hash().unwrap(), action_hash(&encode(&a)));
        assert!(q.action.contains("Withdraw 42 lamports"));
        let mut t = q.clone();
        t.action_hex = hex(&encode(&Action::SetThreshold { threshold: 1 }));
        assert!(t.bytes().unwrap_err().contains("corrupt"));
        assert!(Pending::load(&dir.join("nope.json")).is_err());
        assert_eq!(path_for("abc"), PathBuf::from("abc.pending.json"));
        let _ = std::fs::remove_dir_all(&dir);
    }
}
