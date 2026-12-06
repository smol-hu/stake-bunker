pub mod actions;
pub mod errors;
pub mod falcon_keys;
pub mod pending;
pub mod stake_acct;
pub mod state;
pub mod trust;
pub mod tx;

/// Fresh, empty, unique temp dir for a test (pid + counter + nanos; never reuses leftovers).
#[cfg(test)]
pub(crate) fn fresh_dir(tag: &str) -> std::path::PathBuf {
    use std::sync::atomic::{AtomicU64, Ordering};
    static N: AtomicU64 = AtomicU64::new(0);
    let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
    let d = std::env::temp_dir().join(format!("{tag}-{}-{nanos}-{}", std::process::id(), N.fetch_add(1, Ordering::Relaxed)));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}


/// Shown by `status` and `--help`. Both facts are easy to miss and costly to learn late.
pub const NOTES: &str = "NOTES
  * Every Falcon signature is made at the bunker's current nonce and stays valid until the next execution (execute or one-shot) moves the nonce. Proposing something else does NOT cancel it; to cancel outstanding signatures, execute something (e.g. set-threshold to the current threshold).
  * Withdraw and AuthorizeWithdrawer always need BOTH the quorum of Falcon keys and the stake's withdraw key. If the withdraw key is lost, the funds are stuck.";

pub fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

pub fn unhex(s: &str) -> Result<Vec<u8>, String> {
    if s.len() % 2 != 0 || !s.is_ascii() {
        return Err("odd-length or non-ascii hex".into());
    }
    (0..s.len() / 2)
        .map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).map_err(|e| e.to_string()))
        .collect()
}

#[cfg(test)]
mod tests {
    #[test]
    fn hex_roundtrip() {
        let b = [0u8, 1, 0xab, 0xff];
        assert_eq!(super::hex(&b), "0001abff");
        assert_eq!(super::unhex("0001abff").unwrap(), b);
        assert!(super::unhex("abc").is_err());
        assert!(super::unhex("zz").is_err());
    }
}
