#!/bin/bash
# Differential harness: rcc vs gcc on freestanding cases in tests_rcc/cases/.
# Each case defines _start and exits with its failed-check count (0 = pass).
# rcc is invoked with -I<repo>/include so <stdarg.h> etc. resolve to the
# headers shipped in rcc/include; gcc uses its own headers.
# The gcc run binaries are linked with a small crt-style alignment stub
# (_start aligns the stack, then calls the case entry renamed to
# real_start via -D_start=real_start). Ubuntu gcc emits prologues that
# assume the called-function stack alignment, which the bare ELF entry
# point does not satisfy, so unaligned _start code faults under gcc alone.
# rcc binaries keep the direct _start entry, as produced by a plain
# rcc -nostdlib link.
# Each run writes results.txt and logs/ to its own temporary directory.
# Exit status is 0 only when every rcc/GCC check
# passes (a skipped -m32 subset is allowed); compiler mismatches, compile
# failures, harness/test defects, and optimized-run mismatches exit 1.
export PATH="$PATH:$HOME/.cargo/bin"
set -u

if [ "$#" -gt 1 ]; then
  printf 'Usage: bash %s [path-to-rcc]\n' "$0" >&2
  exit 1
fi

REPO="$(cd "$(dirname "$0")/.." && pwd)" || exit 1
CASES="$REPO/tests_rcc/cases"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/rcc-tests.XXXXXX")" || exit 1
BIN="$WORK/bin"
OBJ="$WORK/obj"
LOGD="$WORK/logs"
RESULTS="$WORK/results.txt"

mkdir -p "$BIN" "$OBJ" "$LOGD" || exit 1
: > "$RESULTS" || exit 1

log() { printf '%s\n' "$*" | tee -a "$RESULTS"; }

if [ "$#" -eq 1 ]; then
  RCC="$1"
  [[ "$RCC" = /* ]] || RCC="$PWD/$RCC"
else
  BUILD_DIR="${CARGO_TARGET_DIR:-$REPO/target}"
  [[ "$BUILD_DIR" = /* ]] || BUILD_DIR="$REPO/$BUILD_DIR"
  RCC="$BUILD_DIR/debug/rcc"
  log "== build rcc =="
  if (cd "$REPO" && timeout 600 cargo build --locked --target-dir "$BUILD_DIR" >"$LOGD/cargo.log" 2>&1); then
    log "BUILD OK"
  else
    log "BUILD FAIL (see $LOGD/cargo.log)"
    tail -20 "$LOGD/cargo.log" || true
    exit 1
  fi
fi
if [ ! -x "$RCC" ]; then
  log "RCC MISSING at $RCC"
  exit 1
fi
log "rcc: $("$RCC" --version 2>&1 | head -1)"
log "gcc: $(gcc --version 2>&1 | head -1)"

cat > "$WORK/stub64.s" <<'EOF'
.globl _start
_start:
  andq $-16, %rsp
  call real_start
  movl $60, %eax
  xorl %edi, %edi
  syscall
EOF
if ! gcc -c -o "$WORK/stub64.o" "$WORK/stub64.s" >"$LOGD/stub64.log" 2>&1; then
  log "Cannot assemble the x86-64 GCC test stub (see $LOGD/stub64.log)"
  exit 1
fi

cat > "$WORK/stub32.s" <<'EOF'
.globl _start
_start:
  andl $-16, %esp
  call real_start
  movl $1, %eax
  xorl %ebx, %ebx
  int $0x80
EOF
m32_stub_ok=0
if gcc -m32 -c -o "$WORK/stub32.o" "$WORK/stub32.s" >"$LOGD/stub32.log" 2>&1; then
  m32_stub_ok=1
fi

run_pass=0; run_rcc_compile_fail=0; run_exit_mismatch=0; run_gcc_fail=0; run_total=0
co_pass=0; co_rcc_fail=0; co_gcc_fail=0; co_total=0
opt_pass=0; opt_rcc_fail=0; opt_exit_mismatch=0; opt_gcc_fail=0; opt_total=0
es_pass=0; es_fail=0; es_total=0

note_exit() {
  # $1 = exit code; prints marker for timeouts, nothing otherwise
  if [ "$1" = "124" ]; then printf ' TIMEOUT'; fi
}

for src in "$CASES"/*.c; do
  base="$(basename "$src" .c)"
  run_total=$((run_total+1))

  timeout 30 "$RCC" -nostdlib -I"$REPO/include" -o "$BIN/$base.rcc" "$src" >"$LOGD/$base.rcc.build.log" 2>&1
  rcc_cc=$?
  timeout 30 gcc -nostdlib -static -fno-builtin -D_start=real_start -o "$BIN/$base.gcc" "$src" "$WORK/stub64.o" >"$LOGD/$base.gcc.build.log" 2>&1
  gcc_cc=$?

  rcc_exit="na"; gcc_exit="na"
  if [ "$rcc_cc" -eq 0 ]; then
    timeout 5 "$BIN/$base.rcc" >/dev/null 2>&1; rcc_exit=$?
  fi
  if [ "$gcc_cc" -eq 0 ]; then
    timeout 5 "$BIN/$base.gcc" >/dev/null 2>&1; gcc_exit=$?
  fi

  if [ "$gcc_cc" -ne 0 ]; then
    status="TESTBUG gcc-compile-fail"; run_gcc_fail=$((run_gcc_fail+1))
  elif [ "$rcc_cc" -ne 0 ]; then
    status="RCCFAIL compile"; run_rcc_compile_fail=$((run_rcc_compile_fail+1))
  elif [ "$gcc_exit" != "$rcc_exit" ]; then
    if [ "$gcc_exit" != "0" ]; then
      status="TESTBUG gcc-exit-nonzero"; run_gcc_fail=$((run_gcc_fail+1))
    else
      status="RCCFAIL exit-mismatch"; run_exit_mismatch=$((run_exit_mismatch+1))
    fi
  elif [ "$gcc_exit" != "0" ]; then
    status="TESTBUG both-exit-nonzero"; run_gcc_fail=$((run_gcc_fail+1))
  else
    status="PASS"; run_pass=$((run_pass+1))
  fi
  log "RUN $base gcc_cc=$gcc_cc rcc_cc=$rcc_cc gcc_exit=$gcc_exit rcc_exit=$rcc_exit$(note_exit "$rcc_exit")$(note_exit "$gcc_exit") $status"

  # Compile-only checks at -O0/-O2/-Os.
  for opt in O0 O2 Os; do
    co_total=$((co_total+1))
    timeout 30 "$RCC" -nostdlib -I"$REPO/include" -c "-$opt" -o "$OBJ/$base.rcc.$opt.o" "$src" >"$LOGD/$base.rcc.$opt.log" 2>&1
    rcc_cc=$?
    timeout 30 gcc -nostdlib -fno-builtin -c "-$opt" -o "$OBJ/$base.gcc.$opt.o" "$src" >"$LOGD/$base.gcc.$opt.log" 2>&1
    gcc_cc=$?
    if [ "$gcc_cc" -ne 0 ]; then
      status="TESTBUG gcc-compile-fail"; co_gcc_fail=$((co_gcc_fail+1))
    elif [ "$rcc_cc" -ne 0 ]; then
      status="RCCFAIL compile"; co_rcc_fail=$((co_rcc_fail+1))
    else
      status="PASS"; co_pass=$((co_pass+1))
    fi
    log "COMPILEONLY $base -$opt gcc_cc=$gcc_cc rcc_cc=$rcc_cc $status"

    # Link and execute the optimized binaries too (compile-only object tests
    # above cannot catch miscompiles that only show up at runtime).
    opt_total=$((opt_total+1))
    timeout 30 "$RCC" -nostdlib -I"$REPO/include" "-$opt" -o "$BIN/$base.rcc.$opt" "$src" >"$LOGD/$base.rcc.$opt.build.log" 2>&1
    rcc_cc=$?
    timeout 30 gcc -nostdlib -static -fno-builtin "-$opt" -D_start=real_start -o "$BIN/$base.gcc.$opt" "$src" "$WORK/stub64.o" >"$LOGD/$base.gcc.$opt.build.log" 2>&1
    gcc_cc=$?
    rcc_exit="na"; gcc_exit="na"
    if [ "$rcc_cc" -eq 0 ]; then
      timeout 5 "$BIN/$base.rcc.$opt" >/dev/null 2>&1; rcc_exit=$?
    fi
    if [ "$gcc_cc" -eq 0 ]; then
      timeout 5 "$BIN/$base.gcc.$opt" >/dev/null 2>&1; gcc_exit=$?
    fi
    if [ "$gcc_cc" -ne 0 ]; then
      status="TESTBUG gcc-compile-fail"; opt_gcc_fail=$((opt_gcc_fail+1))
    elif [ "$rcc_cc" -ne 0 ]; then
      status="RCCFAIL compile"; opt_rcc_fail=$((opt_rcc_fail+1))
    elif [ "$gcc_exit" != "$rcc_exit" ]; then
      if [ "$gcc_exit" != "0" ]; then
        status="TESTBUG gcc-exit-nonzero"; opt_gcc_fail=$((opt_gcc_fail+1))
      else
        status="RCCFAIL exit-mismatch"; opt_exit_mismatch=$((opt_exit_mismatch+1))
      fi
    elif [ "$gcc_exit" != "0" ]; then
      status="TESTBUG both-exit-nonzero"; opt_gcc_fail=$((opt_gcc_fail+1))
    else
      status="PASS"; opt_pass=$((opt_pass+1))
    fi
    log "OPTRUN $base -$opt gcc_cc=$gcc_cc rcc_cc=$rcc_cc gcc_exit=$gcc_exit rcc_exit=$rcc_exit$(note_exit "$rcc_exit")$(note_exit "$gcc_exit") $status"
  done

  # -E / -S smoke tests against rcc.
  es_total=$((es_total+1))
  timeout 30 "$RCC" -E -nostdlib -I"$REPO/include" "$src" >"$LOGD/$base.E.out" 2>"$LOGD/$base.rcc.E.log"
  e_rc=$?
  timeout 30 "$RCC" -S -nostdlib -I"$REPO/include" -o "$LOGD/$base.s" "$src" >"$LOGD/$base.rcc.S.log" 2>&1
  s_rc=$?
  if [ "$e_rc" -eq 0 ] && [ -s "$LOGD/$base.E.out" ] && [ "$s_rc" -eq 0 ] && [ -s "$LOGD/$base.s" ]; then
    status="PASS"; es_pass=$((es_pass+1))
  else
    status="RCCFAIL"; es_fail=$((es_fail+1))
  fi
  log "ES $base E_rc=$e_rc S_rc=$s_rc $status"
done

# ---- -m32 subset ----
m32_pass=0; m32_fail=0; m32_skip=0; m32_total=0
M32_SUBSET="01_arith 02_compare 04_arrays 07_enum 10_goto 11_strings 13_staticlocal 20_comma_shortcircuit 21_incdec 28_vla 30_mem 31_preproc 35_control"

cat > "$WORK/probe32.c" <<'EOF'
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
void _start(void){ ex(42); }
EOF

probe_cc=1
probe_exit="na"
if [ "$m32_stub_ok" -eq 1 ]; then
  timeout 30 gcc -m32 -nostdlib -static -D_start=real_start -o "$WORK/probe32" "$WORK/probe32.c" "$WORK/stub32.o" >"$LOGD/probe32.gcc.log" 2>&1
  probe_cc=$?
  if [ "$probe_cc" -eq 0 ]; then
    timeout 5 "$WORK/probe32" >/dev/null 2>&1; probe_exit=$?
  fi
fi

if [ "$probe_cc" -eq 0 ] && [ "$probe_exit" = "42" ]; then
  log "M32 available (probe exit=$probe_exit)"
  for base in $M32_SUBSET; do
    src="$CASES/$base.c"
    m32_total=$((m32_total+1))
    timeout 30 "$RCC" -m32 -nostdlib -I"$REPO/include" -o "$BIN/$base.rcc32" "$src" >"$LOGD/$base.rcc32.build.log" 2>&1
    rcc_cc=$?
    timeout 30 gcc -m32 -nostdlib -static -fno-builtin -D_start=real_start -o "$BIN/$base.gcc32" "$src" "$WORK/stub32.o" >"$LOGD/$base.gcc32.build.log" 2>&1
    gcc_cc=$?
    rcc_exit="na"; gcc_exit="na"
    if [ "$rcc_cc" -eq 0 ]; then
      timeout 5 "$BIN/$base.rcc32" >/dev/null 2>&1; rcc_exit=$?
    fi
    if [ "$gcc_cc" -eq 0 ]; then
      timeout 5 "$BIN/$base.gcc32" >/dev/null 2>&1; gcc_exit=$?
    fi
    if [ "$gcc_cc" -ne 0 ]; then
      status="TESTBUG gcc-compile-fail"; m32_fail=$((m32_fail+1))
    elif [ "$rcc_cc" -ne 0 ]; then
      status="RCCFAIL compile"; m32_fail=$((m32_fail+1))
    elif [ "$gcc_exit" != "$rcc_exit" ]; then
      status="RCCFAIL exit-mismatch gcc_exit=$gcc_exit"; m32_fail=$((m32_fail+1))
    elif [ "$gcc_exit" != "0" ]; then
      status="TESTBUG both-exit-nonzero"; m32_fail=$((m32_fail+1))
    else
      status="PASS"; m32_pass=$((m32_pass+1))
    fi
    log "M32 $base gcc_cc=$gcc_cc rcc_cc=$rcc_cc gcc_exit=$gcc_exit rcc_exit=$rcc_exit$(note_exit "$rcc_exit") $status"
  done
else
  m32_skip=1
  log "M32 SKIP gcc -m32 unavailable or probe failed (gcc_cc=$probe_cc probe_exit=$probe_exit, see $LOGD)"
fi

log "SUMMARY run: pass=$run_pass rcc_compile_fail=$run_rcc_compile_fail exit_mismatch=$run_exit_mismatch gcc_fail_testbug=$run_gcc_fail total=$run_total"
log "SUMMARY compile-only: pass=$co_pass rcc_fail=$co_rcc_fail gcc_fail_testbug=$co_gcc_fail total=$co_total"
log "SUMMARY opt-run: pass=$opt_pass rcc_compile_fail=$opt_rcc_fail exit_mismatch=$opt_exit_mismatch gcc_fail_testbug=$opt_gcc_fail total=$opt_total"
log "SUMMARY -E/-S smoke (rcc): pass=$es_pass fail=$es_fail total=$es_total"
log "SUMMARY -m32: pass=$m32_pass fail=$m32_fail skip=$m32_skip total=$m32_total"
failures=$((run_rcc_compile_fail + run_exit_mismatch + run_gcc_fail + co_rcc_fail + co_gcc_fail + opt_rcc_fail + opt_exit_mismatch + opt_gcc_fail + es_fail + m32_fail))
log "results: $RESULTS"
log "logs: $LOGD"
if [ "$failures" -ne 0 ]; then
  log "HARNESS RESULT: FAIL ($failures failing checks)"
  exit 1
fi
log "HARNESS RESULT: PASS"
exit 0
