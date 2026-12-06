//! Minimal readers for the native stake account and the Clock sysvar, plus date formatting.

use solana_pubkey::Pubkey;

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub struct StakeMeta {
    pub staker: Pubkey,
    pub withdrawer: Pubkey,
    pub unix_ts: i64,
    pub epoch: u64,
    pub custodian: Pubkey,
}

/// `StakeStateV2::Initialized` (tag 1) or `::Stake` (tag 2): the bincode layout is
/// tag u32 | rent_exempt_reserve u64 | staker | withdrawer | lockup{ts i64, epoch u64, custodian}.
pub fn decode_stake_meta(d: &[u8]) -> Result<StakeMeta, String> {
    if d.len() < 124 {
        return Err(format!("account data is {} bytes, too short for a stake account", d.len()));
    }
    match u32::from_le_bytes(d[0..4].try_into().unwrap()) {
        1 | 2 => {}
        t => return Err(format!("stake account is not initialized/delegated (state tag {t})")),
    }
    let pk = |o: usize| Pubkey::new_from_array(d[o..o + 32].try_into().unwrap());
    Ok(StakeMeta {
        staker: pk(12),
        withdrawer: pk(44),
        unix_ts: i64::from_le_bytes(d[76..84].try_into().unwrap()),
        epoch: u64::from_le_bytes(d[84..92].try_into().unwrap()),
        custodian: pk(92),
    })
}

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub struct Clock {
    pub epoch: u64,
    pub unix_timestamp: i64,
}

/// Clock sysvar: slot u64 | epoch_start_timestamp i64 | epoch u64 | leader_schedule_epoch u64 | unix_timestamp i64.
pub fn decode_clock(d: &[u8]) -> Result<Clock, String> {
    if d.len() < 40 {
        return Err("clock sysvar too short".into());
    }
    Ok(Clock {
        epoch: u64::from_le_bytes(d[16..24].try_into().unwrap()),
        unix_timestamp: i64::from_le_bytes(d[32..40].try_into().unwrap()),
    })
}

impl StakeMeta {
    /// Same rule as the stake program: in force while the timestamp or epoch is in the future.
    pub fn lockup_in_force(&self, c: &Clock) -> bool {
        self.unix_ts > c.unix_timestamp || self.epoch > c.epoch
    }

    /// "<RFC 3339 date>" when the timestamp is what holds the lockup, else "epoch N".
    pub fn locked_until(&self, c: &Clock) -> String {
        if self.unix_ts > c.unix_timestamp {
            rfc3339(self.unix_ts)
        } else {
            format!("epoch {}", self.epoch)
        }
    }
}

/// UTC RFC 3339 (`2099-01-01T00:00:00Z`); absurd years (the `i64::MAX` "forever" lockup) print as `forever`.
pub fn rfc3339(ts: i64) -> String {
    let days = ts.div_euclid(86_400);
    let secs = ts.rem_euclid(86_400);
    // civil-from-days (Howard Hinnant), valid for the whole i64 day range we accept below
    if !(-62_135_596_800..=253_402_300_799).contains(&ts) {
        return "forever".into();
    }
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097);
    let yoe = (doe - doe / 1_460 + doe / 36_524 - doe / 146_096) / 365;
    let y = yoe + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let y = if m <= 2 { y + 1 } else { y };
    format!("{y:04}-{m:02}-{d:02}T{:02}:{:02}:{:02}Z", secs / 3600, secs % 3600 / 60, secs % 60)
}

#[cfg(test)]
mod tests {
    use super::*;
    use solana_stake_interface::state::{Authorized, Lockup, Meta, StakeStateV2};

    #[test]
    fn dates() {
        assert_eq!(rfc3339(0), "1970-01-01T00:00:00Z");
        assert_eq!(rfc3339(4_070_908_800), "2099-01-01T00:00:00Z");
        assert_eq!(rfc3339(1_709_164_800), "2024-02-29T00:00:00Z");
        assert_eq!(rfc3339(i64::MAX), "forever");
    }

    /// Pins the hand decoder to the stake interface's own serialisation.
    #[allow(deprecated)]
    #[test]
    fn meta_decoder_matches_stake_interface() {
        let (s, w, c) = (Pubkey::new_unique(), Pubkey::new_unique(), Pubkey::new_unique());
        let meta = Meta {
            rent_exempt_reserve: 2_282_880,
            authorized: Authorized { staker: s, withdrawer: w },
            lockup: Lockup { unix_timestamp: 4_070_908_800, epoch: 9, custodian: c },
        };
        let mut d = vec![0u8; StakeStateV2::size_of()];
        bincode::serialize_into(&mut d[..], &StakeStateV2::Initialized(meta)).unwrap();
        let m = decode_stake_meta(&d).unwrap();
        assert_eq!(m, StakeMeta { staker: s, withdrawer: w, unix_ts: 4_070_908_800, epoch: 9, custodian: c });
        let clock = Clock { epoch: 5, unix_timestamp: 1_000 };
        assert!(m.lockup_in_force(&clock));
        assert_eq!(m.locked_until(&clock), "2099-01-01T00:00:00Z");
        let by_epoch = StakeMeta { unix_ts: 0, ..m };
        assert_eq!(by_epoch.locked_until(&clock), "epoch 9");
        assert!(!StakeMeta { unix_ts: 0, epoch: 5, ..m }.lockup_in_force(&clock));
        let mut un = vec![0u8; StakeStateV2::size_of()];
        bincode::serialize_into(&mut un[..], &StakeStateV2::Uninitialized).unwrap();
        assert!(decode_stake_meta(&un).is_err());
    }

    #[test]
    fn clock_layout() {
        let mut d = vec![0u8; 40];
        d[16..24].copy_from_slice(&77u64.to_le_bytes());
        d[32..40].copy_from_slice(&1_234i64.to_le_bytes());
        assert_eq!(decode_clock(&d).unwrap(), Clock { epoch: 77, unix_timestamp: 1_234 });
        let c = solana_sdk_ids::sysvar::clock::ID;
        let _ = c;
    }
}
