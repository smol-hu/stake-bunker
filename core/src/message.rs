/// `b"stake-bunker v1" ‖ program_id ‖ bunker ‖ nonce(LE) ‖ action_hash`
pub fn approval_message(
    program_id: &[u8; 32],
    bunker: &[u8; 32],
    nonce: u64,
    action_hash: &[u8; 32],
) -> [u8; 119] {
    let mut m = [0u8; 119];
    m[..15].copy_from_slice(b"stake-bunker v1");
    m[15..47].copy_from_slice(program_id);
    m[47..79].copy_from_slice(bunker);
    m[79..87].copy_from_slice(&nonce.to_le_bytes());
    m[87..].copy_from_slice(action_hash);
    m
}
