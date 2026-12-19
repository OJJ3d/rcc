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

#[test]
fn long_double_literals_keep_extended_precision() {
    // Long double literals must be rounded from their exact decimal value
    // into the x87 80-bit format, not widened from an f64. The low bits are
    // what SQLite's atof1 test compares bit-for-bit.
    let src = r#"
int main(void) {
  long double a = 1.0e-100L;
  long double b = 0.1L;
  /* A widened double converts to itself: no extra precision at all. */
  if ((long double)(double)a == a) return 1;
  if ((long double)(double)b == b) return 2;
  /* Sanity: the values are still right to double precision. */
  if (!((double)a < 1.1e-100 && (double)a > 0.9e-100)) return 3;
  if (!((double)b < 0.11 && (double)b > 0.09)) return 4;
#if defined(__x86_64__) || defined(__i386__)
  {
    unsigned char *p = (unsigned char *)&a;
    /* gcc: 3eb2dff9772470297ebd, stored little-endian mantissa first. */
    if (p[0] != 0xbd || p[1] != 0x7e || p[7] != 0xdf || p[8] != 0xb2 || p[9] != 0x3e) return 5;
  }
#endif
  return 0;
}
"#;
    assert_eq!(compile_and_run("ld_literal_o0", src, "-O0"), 0);
    assert_eq!(compile_and_run("ld_literal_o2", src, "-O2"), 0);
}

#[test]
fn builtin_stpcpy_returns_end_pointer() {
    // __builtin_stpcpy must be typed as returning char*, not int: the result
    // is the end of the copied string, and truncating it to 32 bits yields a
    // wild pointer.
    let src = r#"
char *__builtin_stpcpy(char *, const char *);
int main(void) {
  char dst[20];
  char *end = __builtin_stpcpy(dst, "Hello");
  if (dst[0] != 'H' || dst[4] != 'o' || dst[5] != 0) return 1;
  if (end != dst + 5) return 2;
  return 0;
}
"#;
    assert_eq!(compile_and_run("stpcpy_o0", src, "-O0"), 0);
    assert_eq!(compile_and_run("stpcpy_o2", src, "-O2"), 0);
}

#[test]
fn over_aligned_locals_are_aligned() {
    // The frame is only 16-byte aligned, so objects with larger alignment
    // need an address rounded up at runtime.
    let src = r#"
int main(void) {
  _Alignas(64) char buf[100];
  _Alignas(32) int x = 5;
  buf[0] = 1;
  buf[99] = 2;
  if (((unsigned long)buf) % 64 != 0) return 1;
  if (((unsigned long)&x) % 32 != 0) return 2;
  if (x != 5) return 3;
  if (buf[0] != 1 || buf[99] != 2) return 4;
  return 0;
}
"#;
    assert_eq!(compile_and_run("overalign_o0", src, "-O0"), 0);
    assert_eq!(compile_and_run("overalign_o2", src, "-O2"), 0);
}

#[test]
fn setjmp_longjmp_preserves_live_values() {
    // longjmp returns to the setjmp point along an edge the CFG does not
    // model: a value live across the setjmp call must not share its home
    // with a value defined later in the function.
    let src = r#"
#include <setjmp.h>
#include <stdlib.h>
static jmp_buf *envp;
static void thrower(void) { longjmp(*envp, 1); }
static void check(char **newval) {
  jmp_buf env;
  envp = &env;
  if (setjmp(env) == 0) {
    thrower();
  } else {
    if (**newval != 'h') abort();
    free(*newval);
    *newval = 0;
  }
}
int main(void) {
  char *v = strdup("hello");
  check(&v);
  if (v != 0) return 1;
  return 0;
}
"#;
    assert_eq!(compile_and_run("setjmp_o0", src, "-O0"), 0);
    assert_eq!(compile_and_run("setjmp_o2", src, "-O2"), 0);
}

#[test]
fn wide_integer_division_and_negate() {
    // 128-bit division/modulo used to emit only a 64-bit idiv, and 128-bit
    // unary minus left the high half unnegated. numeric.c relies on both.
    let src = r#"
typedef unsigned __int128 u128;
typedef __int128 i128;
int main(void) {
  volatile unsigned long z = 0;
  u128 a = ((u128)0x123456789abcdef0UL << 64) | (0x1122334455667788UL + z);
  u128 b = ((u128)0xfedcba9876543210UL << 64) | 0x0fedcba987654321UL;
  if ((unsigned long long)(a / 10000) != 0x08319732dfc0a676ULL) return 1;
  if ((unsigned long long)((a / 10000) >> 64) != 0x0000774dfd5a630bULL) return 2;
  if ((unsigned long long)(a % 10000) != 0x1628ULL) return 3;
  if ((unsigned long long)(b % 10000) != 0xfe1ULL) return 4;
  u128 m = ((u128)1 << 100) + 12345 + z;
  if ((unsigned long long)(m / 3) != 0x5555555555556568ULL) return 5;
  if ((unsigned long long)((m / 3) >> 64) != 0x0000000555555555ULL) return 6;
  if ((unsigned long long)(m % 3) != 1) return 7;
  i128 sa = -((i128)0x123456789UL);
  i128 sq = sa / 10000;
  if ((long long)sq != -488671) return 8;
  if ((unsigned long long)((u128)sq >> 64) != 0xffffffffffffffffULL) return 9;
  i128 n1 = -((i128)1);
  if ((u128)n1 != ~(u128)0) return 10;
  return 0;
}
"#;
    assert_eq!(compile_and_run("wide_div_o0", src, "-O0"), 0);
    assert_eq!(compile_and_run("wide_div_o2", src, "-O2"), 0);
}

#[test]
fn bundled_headers_define_limits_and_alignas_markers() {    // <stdint.h> must define the fast/least limit macros, and <stdalign.h>
    // the C11 compatibility markers.
    let dir = temp_dir("headers");
    let c = dir.join("t.c");
    let exe = dir.join("t");
    std::fs::write(&c, r#"
#include <stdint.h>
#include <stdalign.h>
int main(void) {
  if (INT_FAST64_MAX != 9223372036854775807LL) return 1;
  if (INT_FAST32_MAX != 9223372036854775807L) return 2;
  if (UINT_FAST8_MAX != 255) return 3;
  if (INT_LEAST16_MAX != 32767) return 4;
  if (__alignas_is_defined != 1 || __alignof_is_defined != 1) return 5;
  return 0;
}
"#).unwrap();
    let inc = format!("{}/include", env!("CARGO_MANIFEST_DIR"));
    let out = Command::new(rcc())
        .arg(&c).arg("-o").arg(&exe)
        .env("RCC_INCLUDE", inc)
        .output()
        .expect("spawn rcc");
    assert!(out.status.success(), "rcc failed: {}", String::from_utf8_lossy(&out.stderr));
    let code = Command::new(&exe).status().expect("run").code().unwrap_or(-1);
    std::fs::remove_dir_all(&dir).ok();
    assert_eq!(code, 0);
}

#[test]
fn branch_on_load_must_not_move_past_aliasing_store() {
    // A load fused into a conditional branch must not be re-read after an
    // intervening store through an aliasing pointer (PostgreSQL
    // ExecEvalRowNullInt: `bool isnull = *op->resnull; *op->resnull = false;`).
    let src = r#"
__attribute__((noinline)) int g(_Bool *q) {
    _Bool v = *q;
    *q = 0;
    if (v) return 7;
    return 9;
}
__attribute__((noinline)) int h(int *p, int *q) {
    int a = *p;
    *q = 0;
    return a ? 1 : 0;
}
int main(void) {
    _Bool b = 1;
    int x = 5, y = 0;
    if (g(&b) != 7) return 1;
    if (h(&x, &y) != 1) return 2;
    if (h(&x, &x) != 1) return 3;
    return 0;
}
"#;
    assert_eq!(compile_and_run("load_fuse_o0", src, "-O0"), 0);
    assert_eq!(compile_and_run("load_fuse_o1", src, "-O1"), 0);
    assert_eq!(compile_and_run("load_fuse_o2", src, "-O2"), 0);
}

#[test]
fn constant_cast_to_bool_normalizes_to_zero_or_one() {
    // Constant evaluation of a cast to _Bool must produce 0 or 1, and float
    // operands must convert by nonzero-ness, not integer truncation.
    // PostgreSQL's configure stdbool probe uses `(bool)0.5 == true` in an
    // array size; failing it forced bool to be unsigned char and broke
    // BM_VALID return values.
    let src = r#"
#define bool _Bool
#define true 1
#define false 0
char a[(bool)0.5 == true ? 1 : -1];
char b[(_Bool)0.5 == 1 ? 1 : -1];
char c[(_Bool)0.0 == false ? 1 : -1];
char d[(_Bool)-0.0 == false ? 1 : -1];
char e[(_Bool)1e-300 ? 1 : -1];
char f[(bool)2.5 == 1 ? 1 : -1];
char g[(bool)256 == 1 ? 1 : -1];
_Bool g1 = (_Bool)0.5;
_Bool g2 = (_Bool)0.0;
_Bool g3 = (bool)1e-300;
_Bool g4 = (bool)2.5;
int main(void) {
  if ((int)g1 != 1 || (int)g2 != 0 || (int)g3 != 1 || (int)g4 != 1) return 1;
  if (sizeof(a) != 1 || sizeof(f) != 1 || sizeof(g) != 1) return 2;
  return 0;
}
"#;
    assert_eq!(compile_and_run("boolcast_o0", src, "-O0"), 0);
    assert_eq!(compile_and_run("boolcast_o2", src, "-O2"), 0);
}

#[test]
fn nested_function_trampoline_passes_static_chain() {
    // GCC nested function: taking the address must build a trampoline that
    // loads the static chain into %r10 before jumping to the nested body,
    // so indirect calls through a function pointer see the captured locals.
    let src = r#"
void abort(void);
int f0(int (*fn)(int *), int *p) { return (*fn)(p); }
int f1(void) {
  int i = 0;
  int f2(int *p) { i = 1; return *p + 1; }
  return f0(f2, &i);
}
int main(void) {
  if (f1() != 2) abort();
  return 0;
}
"#;
    assert_eq!(compile_and_run("nested_tramp_o0", src, "-O0"), 0);
    assert_eq!(compile_and_run("nested_tramp_o2", src, "-O2"), 0);
}

#[test]
fn o2_ucontext_sigsetjmp_preserves_live_values() {
    let src = r#"
#define _GNU_SOURCE
#undef _FORTIFY_SOURCE
#define _FORTIFY_SOURCE 0
#include <setjmp.h>
#include <stdint.h>
#include <ucontext.h>
typedef struct Coroutine {
  sigjmp_buf env;
  void (*entry)(void *);
  void *entry_arg;
} Coroutine;
static sigjmp_buf caller;
static int ran;
static void target(void *arg) { if (arg) ran++; }
static void trampoline(int lo, int hi) {
  union { void *p; int i[2]; } bits;
  Coroutine *co;
  bits.i[0] = lo;
  bits.i[1] = hi;
  co = bits.p;
  if (!sigsetjmp(co->env, 0)) siglongjmp(caller, 1);
  co->entry(co->entry_arg);
  siglongjmp(caller, 2);
}
int main(void) {
  Coroutine co = {0};
  ucontext_t from, to;
  char stack[65536];
  union { void *p; int i[2]; } bits;
  bits.p = &co;
  if (getcontext(&to)) return 3;
  to.uc_link = &from;
  to.uc_stack.ss_sp = stack;
  to.uc_stack.ss_size = sizeof(stack);
  to.uc_stack.ss_flags = 0;
  makecontext(&to, (void (*)(void))trampoline, 2, bits.i[0], bits.i[1]);
  int state = sigsetjmp(caller, 0);
  if (state == 0) {
    swapcontext(&from, &to);
    return 3;
  }
  if (state == 1) {
    co.entry = target;
    co.entry_arg = &co;
    siglongjmp(co.env, 1);
  }
  return state == 2 && ran == 1 ? 0 : 1;
}
"#;
    assert_eq!(compile_and_run("ucontext_sigsetjmp", src, "-O2"), 0);
}
