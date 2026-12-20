#!/bin/bash
set -u
workspace="$HOME/k"
repo="$(cd "$(dirname "$0")/.." && pwd)" || exit 1
cat > "$workspace/ccwrap" <<'EOF'
#!/bin/bash
# Dispatch hand-written assembly to gcc; everything else to rcc.
skip=0
for a in "$@"; do
  if [ "$skip" = 1 ]; then skip=0; continue; fi
  case "$a" in
    -o) skip=1; continue;;
    -*) continue;;
    *.S|*.s) exec gcc "$@";;
  esac
done
EOF
printf 'exec %q "$@"\n' "$repo/target/release/rcc" >> "$workspace/ccwrap"
chmod +x "$workspace/ccwrap"
cd "$workspace/linux-6.9" || exit 1
echo "=== one file ==="
make -j1 CC="$workspace/ccwrap" init/main.o > "$workspace/one.log" 2>&1
echo "one exit=$?"
tail -15 "$workspace/one.log"
echo "=== vmlinux ==="
timeout 1500 make -j8 CC="$workspace/ccwrap" vmlinux > "$workspace/build.log" 2>&1
echo "build exit=$?"
tail -80 "$workspace/build.log"
