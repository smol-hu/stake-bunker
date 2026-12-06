//! Bincode bytes of the native stake program instructions we CPI into.

const AUTHORIZE: u32 = 1;
const WITHDRAW: u32 = 4;
const SET_LOCKUP: u32 = 6;
const STAKE_AUTHORIZE_WITHDRAWER: u32 = 1;

pub fn withdraw_data(lamports: u64) -> [u8; 12] {
    let mut d = [0u8; 12];
    d[..4].copy_from_slice(&WITHDRAW.to_le_bytes());
    d[4..].copy_from_slice(&lamports.to_le_bytes());
    d
}

pub fn authorize_withdrawer_data(new: &[u8; 32]) -> [u8; 40] {
    let mut d = [0u8; 40];
    d[..4].copy_from_slice(&AUTHORIZE.to_le_bytes());
    d[4..36].copy_from_slice(new);
    d[36..].copy_from_slice(&STAKE_AUTHORIZE_WITHDRAWER.to_le_bytes());
    d
}

/// Writes `SetLockup(LockupArgs)` into `out` and returns the used length.
pub fn set_lockup_data(
    unix_ts: Option<i64>,
    epoch: Option<u64>,
    custodian: Option<&[u8; 32]>,
    out: &mut [u8; 55],
) -> usize {
    out[..4].copy_from_slice(&SET_LOCKUP.to_le_bytes());
    let mut n = 4;
    match unix_ts {
        Some(v) => {
            out[n] = 1;
            out[n + 1..n + 9].copy_from_slice(&v.to_le_bytes());
            n += 9;
        }
        None => {
            out[n] = 0;
            n += 1;
        }
    }
    match epoch {
        Some(v) => {
            out[n] = 1;
            out[n + 1..n + 9].copy_from_slice(&v.to_le_bytes());
            n += 9;
        }
        None => {
            out[n] = 0;
            n += 1;
        }
    }
    match custodian {
        Some(c) => {
            out[n] = 1;
            out[n + 1..n + 33].copy_from_slice(c);
            n += 33;
        }
        None => {
            out[n] = 0;
            n += 1;
        }
    }
    n
}
