/// Length of a raw (unprepared) Falcon-512 public key.
pub const RAW_PUBKEY_LEN: usize = 897;

/// Largest `Action::encode` output (`ReplaceKey`: tag + index + 897-byte key).
pub const MAX_ENCODED_LEN: usize = 2 + RAW_PUBKEY_LEN;

/// First byte of each encoded `Action` variant.
pub const TAG_WITHDRAW: u8 = 0;
pub const TAG_AUTHORIZE_WITHDRAWER: u8 = 1;
pub const TAG_SET_LOCKUP: u8 = 2;
pub const TAG_REPLACE_KEY: u8 = 3;
pub const TAG_SET_THRESHOLD: u8 = 4;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CoreError {
    InvalidTag,
    TooShort,
    TrailingBytes,
    InvalidOption,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Action {
    Withdraw { stake: [u8; 32], recipient: [u8; 32], lamports: u64 },
    AuthorizeWithdrawer { stake: [u8; 32], new_withdrawer: [u8; 32] },
    SetLockup {
        stake: [u8; 32],
        unix_ts: Option<i64>,
        epoch: Option<u64>,
        custodian: Option<[u8; 32]>,
    },
    ReplaceKey { index: u8, raw_pk: [u8; RAW_PUBKEY_LEN] },
    SetThreshold { threshold: u8 },
}

struct Writer<'a> {
    out: &'a mut [u8],
    n: usize,
}

impl Writer<'_> {
    fn put(&mut self, b: &[u8]) {
        self.out[self.n..self.n + b.len()].copy_from_slice(b);
        self.n += b.len();
    }
    fn opt<const N: usize>(&mut self, v: Option<[u8; N]>) {
        match v {
            Some(b) => {
                self.put(&[1]);
                self.put(&b);
            }
            None => self.put(&[0]),
        }
    }
}

struct Reader<'a> {
    data: &'a [u8],
    n: usize,
}

impl Reader<'_> {
    fn take<const N: usize>(&mut self) -> Result<[u8; N], CoreError> {
        let end = self.n + N;
        let s = self.data.get(self.n..end).ok_or(CoreError::TooShort)?;
        self.n = end;
        let mut a = [0u8; N];
        a.copy_from_slice(s);
        Ok(a)
    }
    fn opt<const N: usize>(&mut self) -> Result<Option<[u8; N]>, CoreError> {
        match self.take::<1>()?[0] {
            0 => Ok(None),
            1 => Ok(Some(self.take::<N>()?)),
            _ => Err(CoreError::InvalidOption),
        }
    }
}

impl Action {
    /// Writes the encoding into `out` and returns its length. `out` must be
    /// large enough (the maximum is `MAX_ENCODED_LEN`, for `ReplaceKey`).
    pub fn encode(&self, out: &mut [u8]) -> usize {
        let mut w = Writer { out, n: 0 };
        match self {
            Action::Withdraw { stake, recipient, lamports } => {
                w.put(&[TAG_WITHDRAW]);
                w.put(stake);
                w.put(recipient);
                w.put(&lamports.to_le_bytes());
            }
            Action::AuthorizeWithdrawer { stake, new_withdrawer } => {
                w.put(&[TAG_AUTHORIZE_WITHDRAWER]);
                w.put(stake);
                w.put(new_withdrawer);
            }
            Action::SetLockup { stake, unix_ts, epoch, custodian } => {
                w.put(&[TAG_SET_LOCKUP]);
                w.put(stake);
                w.opt(unix_ts.map(i64::to_le_bytes));
                w.opt(epoch.map(u64::to_le_bytes));
                w.opt(*custodian);
            }
            Action::ReplaceKey { index, raw_pk } => {
                w.put(&[TAG_REPLACE_KEY, *index]);
                w.put(raw_pk);
            }
            Action::SetThreshold { threshold } => w.put(&[TAG_SET_THRESHOLD, *threshold]),
        }
        w.n
    }

    pub fn decode(data: &[u8]) -> Result<Action, CoreError> {
        let mut r = Reader { data, n: 0 };
        let a = match r.take::<1>()?[0] {
            TAG_WITHDRAW => Action::Withdraw {
                stake: r.take()?,
                recipient: r.take()?,
                lamports: u64::from_le_bytes(r.take()?),
            },
            TAG_AUTHORIZE_WITHDRAWER => {
                Action::AuthorizeWithdrawer { stake: r.take()?, new_withdrawer: r.take()? }
            }
            TAG_SET_LOCKUP => Action::SetLockup {
                stake: r.take()?,
                unix_ts: r.opt()?.map(i64::from_le_bytes),
                epoch: r.opt()?.map(u64::from_le_bytes),
                custodian: r.opt()?,
            },
            TAG_REPLACE_KEY => Action::ReplaceKey { index: r.take::<1>()?[0], raw_pk: r.take()? },
            TAG_SET_THRESHOLD => Action::SetThreshold { threshold: r.take::<1>()?[0] },
            _ => return Err(CoreError::InvalidTag),
        };
        if r.n != data.len() {
            return Err(CoreError::TrailingBytes);
        }
        Ok(a)
    }
}

pub fn action_hash(bytes: &[u8]) -> [u8; 32] {
    solana_sha256_hasher::hash(bytes).to_bytes()
}
