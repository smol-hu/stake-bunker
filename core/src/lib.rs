//! Shared by the on-chain program and the CLI so signed bytes equal verified bytes.
#![no_std]

mod action;
mod message;
pub mod stake_ix;

pub use action::{
    action_hash, Action, CoreError, MAX_ENCODED_LEN, RAW_PUBKEY_LEN, TAG_AUTHORIZE_WITHDRAWER,
    TAG_REPLACE_KEY, TAG_SET_LOCKUP, TAG_SET_THRESHOLD, TAG_WITHDRAW,
};
pub use message::approval_message;
