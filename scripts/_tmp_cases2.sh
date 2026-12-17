#!/bin/bash
# temporary harness for tests_rcc/cases2
set -u
cd "$(dirname "$0")/.."
R=target/release/rcc
W="$HOME/rcc-c2"
rm -rf "$W"
mkdir -p "$W/bin" "$W/log"
printf '.globl _start\n_start:\n andq $-16, %%rsp\n call real_start\n movl $60, %%eax\n xorl %%edi, %%edi\n syscall\n' > "$W/stub64.s"
gcc -c -o "$W/stub64.o" "$W/stub64.s"
pass=0; fail=0
for src in tests_rcc/cases2/*.c; do
  b=$(basename "$src" .c)
  timeout 60 "$R" -nostdlib -Iinclude -o "$W/bin/$b.rcc" "$src" >"$W/log/$b.rcc.log" 2>&1
  rc=$?
  timeout 60 gcc -nostdlib -static -D_start=real_start -o "$W/bin/$b.gcc" "$src" "$W/stub64.o" >"$W/log/$b.gcc.log" 2>&1
  gc=$?
  re=na; ge=na
  [ $rc -eq 0 ] && { timeout 10 "$W/bin/$b.rcc" >/dev/null 2>&1; re=$?; }
  [ $gc -eq 0 ] && { timeout 10 "$W/bin/$b.gcc" >/dev/null 2>&1; ge=$?; }
  if [ $gc -ne 0 ]; then st=GCCFAIL
  elif [ $rc -ne 0 ]; then st=RCCCOMPILE
  elif [ "$re" != "$ge" ]; then st=MISMATCH
  else st=PASS
  fi
  [ "$st" = PASS ] && pass=$((pass+1)) || fail=$((fail+1))
  echo "$b gcc_cc=$gc rcc_cc=$rc gcc_exit=$ge rcc_exit=$re $st"
done
echo "SUMMARY pass=$pass fail=$fail"
