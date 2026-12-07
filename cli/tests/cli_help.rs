//! `--help` must carry the two facts users learn too late (carry-over ruling 9).

use std::process::Command;

fn help(args: &[&str]) -> String {
    let o = Command::new(env!("CARGO_BIN_EXE_bunker")).args(args).arg("--help").output().unwrap();
    assert!(o.status.success());
    String::from_utf8_lossy(&o.stdout).into_owned()
}

#[test]
fn help_mentions_nonce_and_withdraw_key_facts() {
    for args in [&[][..], &["propose"], &["execute"], &["sign"]] {
        let h = help(args);
        assert!(h.contains("stays valid until the next execution"), "{args:?}: {h}");
        assert!(h.contains("Proposing something else does NOT cancel it"), "{args:?}: {h}");
        assert!(h.contains("BOTH the quorum of Falcon keys"), "{args:?}: {h}");
        assert!(h.contains("If the withdraw key is lost, the funds are stuck"), "{args:?}: {h}");
    }
}

#[test]
fn approvers_can_pin_a_new_custodian_with_expect_key() {
    // m2: approve, sign and execute --oneshot run the danger checks (incl. the trust gate for a
    // migrate-custodian target) and accept --expect-key for it
    for args in [&["approve"][..], &["sign"], &["execute"], &["propose", "migrate-custodian"]] {
        let h = help(args);
        assert!(h.contains("--expect-key"), "{args:?}: {h}");
    }
}

fn fresh_dir(tag: &str) -> std::path::PathBuf {
    use std::sync::atomic::{AtomicU64, Ordering};
    static N: AtomicU64 = AtomicU64::new(0);
    let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
    let d = std::env::temp_dir().join(format!("{tag}-{}-{nanos}-{}", std::process::id(), N.fetch_add(1, Ordering::Relaxed)));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

#[test]
fn keygen_refuses_to_overwrite_and_writes_pub() {
    let d = fresh_dir("kg");
    let f = d.join("a.falcon");
    let run = || Command::new(env!("CARGO_BIN_EXE_bunker")).args(["keygen", "--out"]).arg(&f).output().unwrap();
    assert!(run().status.success());
    assert_eq!(std::fs::read(d.join("a.falcon.pub")).unwrap().len(), 897);
    let second = run();
    assert!(!second.status.success());
    assert!(String::from_utf8_lossy(&second.stderr).contains("refusing to overwrite"));
    let _ = std::fs::remove_dir_all(&d);
}

#[test]
fn approve_without_yes_or_a_terminal_is_refused_before_any_rpc() {
    use std::process::Stdio;
    let o = Command::new(env!("CARGO_BIN_EXE_bunker"))
        .args(["approve", "--bunker", "11111111111111111111111111111111", "--key", "nope"])
        .stdin(Stdio::null())
        .output()
        .unwrap();
    let e = String::from_utf8_lossy(&o.stderr);
    assert!(!o.status.success() && e.contains("--yes") && e.contains("not a terminal"), "{e}");
    let o = Command::new(env!("CARGO_BIN_EXE_bunker"))
        .args(["execute", "--bunker", "11111111111111111111111111111111", "--oneshot"])
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert!(String::from_utf8_lossy(&o.stderr).contains("--yes"));
}

#[cfg(unix)]
#[test]
fn keygen_writes_secret_0600() {
    use std::os::unix::fs::PermissionsExt;
    let d = fresh_dir("kg6");
    let f = d.join("k.falcon");
    let o = Command::new(env!("CARGO_BIN_EXE_bunker")).args(["keygen", "--out"]).arg(&f).output().unwrap();
    assert!(o.status.success());
    assert_eq!(std::fs::metadata(&f).unwrap().permissions().mode() & 0o777, 0o600);
    let _ = std::fs::remove_dir_all(&d);
}

#[test]
fn help_lists_verifier() {
    for args in [&[][..], &["status"], &["execute"]] {
        let h = help(args);
        assert!(h.contains("--verifier"), "{args:?}: {h}");
    }
}

#[test]
fn verifier_needs_program_id() {
    let o = Command::new(env!("CARGO_BIN_EXE_bunker"))
        .env_remove("BUNKER_PROGRAM_ID")
        .args(["--verifier", "11111111111111111111111111111111", "status", "--bunker", "11111111111111111111111111111111"])
        .output()
        .unwrap();
    let e = String::from_utf8_lossy(&o.stderr);
    assert!(!o.status.success() && e.contains("--verifier is only for a lean-bunker --program-id"), "{e}");
}
