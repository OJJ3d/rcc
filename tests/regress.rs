use std::path::PathBuf;
use std::process::Command;

fn rcc() -> &'static str {
    env!("CARGO_BIN_EXE_rcc")
}

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "rcc_regress_{}_{}_{}",
        tag,
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn compile_and_run(tag: &str, src: &str, opt: &str) -> i32 {
    let dir = temp_dir(tag);
    let c = dir.join("t.c");
    let exe = dir.join("t");
    std::fs::write(&c, src).unwrap();
    let out = Command::new(rcc())
        .arg(opt)
        .arg(&c)
        .arg("-o")
        .arg(&exe)
        .output()
        .expect("spawn rcc");
    assert!(
        out.status.success(),
        "rcc {opt} failed: {}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let status = Command::new(&exe).status().expect("run compiled program");
    let code = status.code().unwrap_or(-1);
    std::fs::remove_dir_all(&dir).ok();
    code
}

#[test]
fn o2_double_post_increment_store_uses_old_pointer() {
    // hex() from SQLite 3.46: the second *(z++) store must use the pointer
    // value before the loop-carried phi's home is overwritten by the next
    // iteration's pointer.
    let src = r#"
static const char hexdigits[] = "0123456789ABCDEF";
static int hexenc(const unsigned char *pBlob, int n, char *z) {
  int i;
  char *zHex = z;
  for (i = 0; i < n; i++, pBlob++) {
    unsigned char c = *pBlob;
    *(z++) = hexdigits[(c >> 4) & 0xf];
    *(z++) = hexdigits[c & 0xf];
  }
  *z = 0;
  return (int)(z - zHex);
}
int main(void) {
  char buf[32];
  unsigned char b[8] = {0x01,0x23,0x45,0x67,0x89,0xab,0xcd,0xef};
  int len = hexenc(b, 8, buf);
  if (len != 16) return 1;
  if (buf[0] != '0' || buf[1] != '1' || buf[14] != 'E' || buf[15] != 'F' || buf[16] != 0) return 2;
  return 0;
}
"#;
    assert_eq!(compile_and_run("double_postinc", src, "-O2"), 0);
    assert_eq!(compile_and_run("double_postinc_o0", src, "-O0"), 0);
}
