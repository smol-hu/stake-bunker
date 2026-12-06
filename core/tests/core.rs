use stake_bunker_core::stake_ix;
use stake_bunker_core::{action_hash, approval_message, Action, CoreError, MAX_ENCODED_LEN};
use solana_pubkey::Pubkey;
use solana_stake_interface::instruction as si;
use solana_stake_interface::instruction::LockupArgs;
use solana_stake_interface::state::StakeAuthorize;

fn all_variants() -> [Action; 6] {
    let mut pk = [0u8; 897];
    for (i, b) in pk.iter_mut().enumerate() {
        *b = (i % 251) as u8;
    }
    [
        Action::Withdraw { stake: [1; 32], recipient: [2; 32], lamports: 0x0102_0304_0506_0708 },
        Action::AuthorizeWithdrawer { stake: [3; 32], new_withdrawer: [4; 32] },
        Action::SetLockup { stake: [5; 32], unix_ts: Some(-7), epoch: Some(9), custodian: Some([6; 32]) },
        Action::SetLockup { stake: [5; 32], unix_ts: None, epoch: None, custodian: None },
        Action::ReplaceKey { index: 2, raw_pk: pk },
        Action::SetThreshold { threshold: 2 },
    ]
}

fn enc(a: &Action) -> Vec<u8> {
    let mut buf = [0u8; MAX_ENCODED_LEN];
    let n = a.encode(&mut buf);
    buf[..n].to_vec()
}

#[test]
fn roundtrip_every_variant() {
    for a in all_variants() {
        let bytes = enc(&a);
        assert_eq!(Action::decode(&bytes).unwrap(), a);
    }
    assert_eq!(enc(&all_variants()[0]).len(), 1 + 32 + 32 + 8);
    assert_eq!(enc(&all_variants()[3]).len(), 1 + 32 + 3);
    assert_eq!(enc(&all_variants()[4]).len(), 1 + 1 + 897);
    assert_eq!(enc(&all_variants()[5]), vec![4, 2]);
    // little endian lamports right after the two pubkeys
    assert_eq!(&enc(&all_variants()[0])[65..], &0x0102_0304_0506_0708u64.to_le_bytes());
}

#[test]
fn set_lockup_fixed_byte_layout() {
    let a = Action::SetLockup {
        stake: [0xa1; 32],
        unix_ts: Some(0x0102_0304_0506_0708),
        epoch: Some(0x1112_1314_1516_1718),
        custodian: Some([0xc3; 32]),
    };
    let b = enc(&a);
    assert_eq!(b.len(), 84);
    assert_eq!(b[0], 2);
    assert_eq!(&b[1..33], &[0xa1; 32]);
    assert_eq!(b[33], 1);
    assert_eq!(&b[34..42], &0x0102_0304_0506_0708i64.to_le_bytes());
    assert_eq!(b[42], 1);
    assert_eq!(&b[43..51], &0x1112_1314_1516_1718u64.to_le_bytes());
    assert_eq!(b[51], 1);
    assert_eq!(&b[52..84], &[0xc3; 32]);
}

#[test]
fn authorize_withdrawer_field_order() {
    let a = Action::AuthorizeWithdrawer { stake: [0x11; 32], new_withdrawer: [0x22; 32] };
    let b = enc(&a);
    assert_eq!(b.len(), 65);
    assert_eq!(b[0], 1);
    assert_eq!(&b[1..33], &[0x11; 32]);
    assert_eq!(&b[33..65], &[0x22; 32]);
}

#[test]
fn decode_rejects_trailing_and_short() {
    assert_eq!(Action::decode(&[]), Err(CoreError::TooShort));
    assert_eq!(Action::decode(&[9, 0]), Err(CoreError::InvalidTag));
    for a in all_variants() {
        let bytes = enc(&a);
        let mut long = bytes.clone();
        long.push(0);
        assert_eq!(Action::decode(&long), Err(CoreError::TrailingBytes));
        assert_eq!(Action::decode(&bytes[..bytes.len() - 1]), Err(CoreError::TooShort));
    }
    // bad Option tag
    let mut bytes = enc(&all_variants()[3]);
    bytes[33] = 2;
    assert_eq!(Action::decode(&bytes), Err(CoreError::InvalidOption));
}

#[test]
fn message_layout() {
    let prog = [7u8; 32];
    let bunker = [8u8; 32];
    let h = action_hash(b"hello");
    let m = approval_message(&prog, &bunker, 0x1122_3344_5566_7788, &h);
    assert_eq!(m.len(), 119);
    assert_eq!(&m[..15], b"stake-bunker v1");
    assert_eq!(&m[15..47], &prog);
    assert_eq!(&m[47..79], &bunker);
    assert_eq!(&m[79..87], &0x1122_3344_5566_7788u64.to_le_bytes());
    assert_eq!(&m[87..], &h);
    // sha256("abc")
    let abc = action_hash(b"abc");
    let expect: [u8; 32] = [
        0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23,
        0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad,
    ];
    assert_eq!(abc, expect);
}

#[test]
fn stake_bytes_match_reference() {
    let k = |b: u8| Pubkey::new_from_array([b; 32]);

    let r = si::withdraw(&k(1), &k(2), &k(3), 123_456_789, None);
    assert_eq!(r.data, stake_ix::withdraw_data(123_456_789));

    let r = si::authorize(&k(1), &k(2), &k(4), StakeAuthorize::Withdrawer, None);
    assert_eq!(r.data, stake_ix::authorize_withdrawer_data(&[4; 32]));

    let cases = [
        (Some(5i64), Some(6u64), Some([7u8; 32])),
        (None, None, None),
        (Some(0), Some(0), None),
        (None, Some(u64::MAX), Some([9; 32])),
        (Some(i64::MIN), None, None),
    ];
    for (ts, ep, cu) in cases {
        let args = LockupArgs {
            unix_timestamp: ts,
            epoch: ep,
            custodian: cu.map(Pubkey::new_from_array),
        };
        let r = si::set_lockup(&k(1), &args, &k(2));
        let mut out = [0u8; 55];
        let n = stake_ix::set_lockup_data(ts, ep, cu.as_ref(), &mut out);
        assert_eq!(&out[..n], &r.data[..], "{ts:?} {ep:?} {cu:?}");
    }
}
