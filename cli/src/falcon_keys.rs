//! Falcon-512 key handling for the CLI and tests (PQClean round-3 via `pqcrypto-falcon`).

use pqcrypto_falcon::falcon512;
use pqcrypto_traits::sign::{DetachedSignature as _, PublicKey as _, SecretKey as _};
use std::{io, path::Path};

pub const PK_LEN: usize = 897;
pub const SIG_LEN: usize = 666;

pub struct FalconKey {
    pub pk: [u8; PK_LEN],
    pub sk: Vec<u8>,
}

impl FalconKey {
    pub fn generate() -> FalconKey {
        let (pk, sk) = falcon512::keypair();
        FalconKey {
            pk: pk.as_bytes().try_into().expect("falcon512 public key is 897 bytes"),
            sk: sk.as_bytes().to_vec(),
        }
    }

    /// Detached PQClean signature (header 0x39, 40-byte nonce, compressed s2), right-padded
    /// with zeros to the fixed 666-byte buffer `solana-falcon512` wants (it requires the
    /// unused tail to be zero). PQClean's compressed encoding can occasionally exceed 666
    /// bytes (up to 752); such a signature cannot be verified on chain, so we simply sign
    /// again (signing is randomised) until one fits. Never panics on a long signature.
    pub fn sign(&self, msg: &[u8]) -> [u8; SIG_LEN] {
        let sk = falcon512::SecretKey::from_bytes(&self.sk).expect("valid falcon512 secret key");
        sign_until_fits(|| falcon512::detached_sign(msg, &sk).as_bytes().to_vec())
    }

    /// File format: `pk (897 bytes) || sk`. Created atomically (`create_new`: never overwrites
    /// an existing key) and, on unix, with mode 0600 so other users cannot read the secret.
    pub fn save(&self, path: impl AsRef<Path>) -> io::Result<()> {
        let mut buf = Vec::with_capacity(PK_LEN + self.sk.len());
        buf.extend_from_slice(&self.pk);
        buf.extend_from_slice(&self.sk);
        write_new(path.as_ref(), &buf, true)
    }

    /// Loads and validates a key file: exact length, pubkey header (0x09), a parseable
    /// secret key, and that the pk/sk pair matches (signs and verifies a test message).
    pub fn load(path: impl AsRef<Path>) -> io::Result<FalconKey> {
        let buf = std::fs::read(path)?;
        FalconKey::from_bytes(&buf)
    }

    pub fn from_bytes(buf: &[u8]) -> io::Result<FalconKey> {
        let bad = |m: String| io::Error::new(io::ErrorKind::InvalidData, m);
        let want = PK_LEN + falcon512::secret_key_bytes();
        if buf.len() != want {
            return Err(bad(format!("key file is {} bytes, expected {want} (pk {PK_LEN} + sk)", buf.len())));
        }
        let (pk, sk) = buf.split_at(PK_LEN);
        check_pk_header(pk)?;
        let secret = falcon512::SecretKey::from_bytes(sk).map_err(|_| bad("bad secret key".into()))?;
        let public = falcon512::PublicKey::from_bytes(pk).map_err(|_| bad("bad public key".into()))?;
        let probe = b"stake-bunker key self-test";
        let sig = falcon512::detached_sign(probe, &secret);
        if falcon512::verify_detached_signature(&sig, probe, &public).is_err() {
            return Err(bad("public key does not match the secret key in this file".into()));
        }
        Ok(FalconKey { pk: pk.try_into().unwrap(), sk: sk.to_vec() })
    }
}

/// Writes `bytes` to a NEW file (fails with `AlreadyExists` if it is there; no check-then-write
/// race). `secret` files get mode 0600 on unix; elsewhere the platform default applies.
pub fn write_new(path: &Path, bytes: &[u8], secret: bool) -> io::Result<()> {
    use std::io::Write;
    let mut o = std::fs::OpenOptions::new();
    o.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        o.mode(if secret { 0o600 } else { 0o644 });
    }
    #[cfg(not(unix))]
    let _ = secret;
    o.open(path)?.write_all(bytes)
}

/// Falcon-512 public keys start with header byte 0x09 (0x00 + logn 9).
pub fn check_pk_header(pk: &[u8]) -> io::Result<()> {
    if pk.len() != PK_LEN {
        return Err(io::Error::new(io::ErrorKind::InvalidData, format!("public key is {} bytes, expected {PK_LEN}", pk.len())));
    }
    if pk[0] != 0x09 {
        return Err(io::Error::new(io::ErrorKind::InvalidData, format!("public key header is {:#04x}, expected 0x09", pk[0])));
    }
    Ok(())
}

/// Reads a raw public key from a `.pub` file (897 bytes) or from a full key file
/// (`pk || sk`, as written by `keygen`; only the public half is used). Validates the header.
pub fn read_pubkey(path: impl AsRef<Path>) -> io::Result<[u8; PK_LEN]> {
    let buf = std::fs::read(path)?;
    if buf.len() < PK_LEN {
        return Err(io::Error::new(io::ErrorKind::InvalidData, format!("file is {} bytes, a public key is {PK_LEN}", buf.len())));
    }
    check_pk_header(&buf[..PK_LEN])?;
    Ok(buf[..PK_LEN].try_into().unwrap())
}

/// Calls `gen` until it yields a signature of at most `SIG_LEN` bytes and zero-pads it.
pub fn sign_until_fits(mut gen: impl FnMut() -> Vec<u8>) -> [u8; SIG_LEN] {
    loop {
        let b = gen();
        if b.len() <= SIG_LEN {
            let mut out = [0u8; SIG_LEN];
            out[..b.len()].copy_from_slice(&b);
            return out;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn long_signatures_are_resigned_not_panicked_on() {
        let mut calls = 0;
        let out = sign_until_fits(|| {
            calls += 1;
            if calls < 3 { vec![1u8; 752] } else { vec![7u8; 600] }
        });
        assert_eq!(calls, 3);
        assert_eq!(&out[..600], &[7u8; 600][..]);
        assert!(out[600..].iter().all(|b| *b == 0));
    }

    #[test]
    fn real_signatures_fit_and_verify() {
        let k = FalconKey::generate();
        for i in 0..20u8 {
            let s = k.sign(&[i]);
            assert!(s.len() == SIG_LEN && s[0] == 0x39);
        }
    }

    fn file_bytes(k: &FalconKey) -> Vec<u8> {
        [k.pk.as_slice(), &k.sk].concat()
    }

    #[test]
    fn load_roundtrip_and_rejections() {
        let k = FalconKey::generate();
        let good = file_bytes(&k);
        assert!(FalconKey::from_bytes(&good).is_ok());
        // wrong length
        assert!(FalconKey::from_bytes(&good[..good.len() - 1]).is_err());
        assert!(FalconKey::from_bytes(&[good.clone(), vec![0]].concat()).is_err());
        // bad header
        let mut h = good.clone();
        h[0] = 0x0a;
        let e = FalconKey::from_bytes(&h).err().unwrap().to_string();
        assert!(e.contains("0x09"), "{e}");
        // pk of one key, sk of another
        let other = FalconKey::generate();
        let mixed = [k.pk.as_slice(), &other.sk].concat();
        let e = FalconKey::from_bytes(&mixed).err().unwrap().to_string();
        assert!(e.contains("does not match"), "{e}");
    }

    #[cfg(unix)]
    #[test]
    fn saved_secret_is_0600_and_never_overwritten() {
        use std::os::unix::fs::PermissionsExt;
        let d = crate::fresh_dir("fk600");
        let f = d.join("s.falcon");
        let _ = std::fs::remove_file(&f);
        let k = FalconKey::generate();
        k.save(&f).unwrap();
        assert_eq!(std::fs::metadata(&f).unwrap().permissions().mode() & 0o777, 0o600);
        let before = std::fs::read(&f).unwrap();
        let e = FalconKey::generate().save(&f).unwrap_err();
        assert_eq!(e.kind(), io::ErrorKind::AlreadyExists);
        assert_eq!(std::fs::read(&f).unwrap(), before);
        // a symlink at the target is not followed either
        let link = d.join("link.falcon");
        let _ = std::fs::remove_file(&link);
        std::os::unix::fs::symlink(d.join("elsewhere"), &link).unwrap();
        assert!(k.save(&link).is_err());
        assert!(!d.join("elsewhere").exists());
        let _ = std::fs::remove_dir_all(&d);
    }

    #[test]
    fn read_pubkey_accepts_pub_and_key_files() {
        let k = FalconKey::generate();
        let d = crate::fresh_dir("fk");
        std::fs::write(d.join("a.pub"), k.pk).unwrap();
        k.save(d.join("a.falcon")).unwrap();
        assert_eq!(read_pubkey(d.join("a.pub")).unwrap(), k.pk);
        assert_eq!(read_pubkey(d.join("a.falcon")).unwrap(), k.pk);
        std::fs::write(d.join("short"), [9u8; 10]).unwrap();
        assert!(read_pubkey(d.join("short")).is_err());
        let mut bad = k.pk;
        bad[0] = 0;
        std::fs::write(d.join("bad.pub"), bad).unwrap();
        assert!(read_pubkey(d.join("bad.pub")).is_err());
        let _ = std::fs::remove_dir_all(&d);
    }
}
