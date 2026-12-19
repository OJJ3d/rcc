#!/bin/bash
set -u
workspace="$HOME/k"
repo="$(cd "$(dirname "$0")/.." && pwd)" || exit 1
cd "$workspace/linux-6.9" || exit 1
echo "=== selected config ==="
grep -nE 'CONFIG_(PRINTK|TTY|SERIAL_8250|SERIAL_8250_CONSOLE|BINFMT_ELF|BLK_DEV_INITRD|RD_GZIP|EARLY_PRINTK|WERROR|UNWINDER_ORC|UNWINDER_FRAME_POINTER|UNWINDER_GUESS|STACK_VALIDATION|64BIT|X86_64|SMP|MODULES|JUMP_LABEL|RETPOLINE|MITIGATION_RETPOLINE|STACKPROTECTOR)=' .config || true
echo "=== tree ==="
du -sh "$workspace/linux-6.9"
echo "=== ccwrap ==="
cat > "$workspace/ccwrap" <<'EOF'
#!/bin/bash
for a in "$@"; do
  case "$a" in
    *.S|*.s) exec gcc "$@";;
  esac
done
EOF
printf 'exec %q "$@"\n' "$repo/target/release/rcc" >> "$workspace/ccwrap"
chmod +x "$workspace/ccwrap"
"$workspace/ccwrap" --version | head -1
echo "=== single file build (init/main.o) ==="
make -j1 V=1 CC="$workspace/ccwrap" init/main.o > "$workspace/one.log" 2>&1
echo "exit=$?"
tail -40 "$workspace/one.log"
