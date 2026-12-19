#!/bin/bash
set -euo pipefail

if [[ $# -gt 1 || $(uname -s) != Linux || $(uname -m) != x86_64 ]]; then
  printf 'Usage on x86-64 Linux: bash %s [output-parent]\n' "$0" >&2
  exit 1
fi

repo="$(cd "$(dirname "$0")/.." && pwd)"
output="${1:-$repo/dist}"
version="$(sed -n 's/^version = "\([^"]*\)"[[:space:]]*$/\1/p' "$repo/Cargo.toml")"
if [[ ! "$version" =~ ^[0-9]+\.[0-9]+\.[0-9]+([+-][0-9A-Za-z.+-]+)?$ ]]; then
  printf 'Could not read the package version from %s/Cargo.toml.\n' "$repo" >&2
  exit 1
fi
bundle="rcc-$version-linux-x86_64"

mkdir -p -- "$output"
output="$(cd "$output" && pwd)"
destination="$output/$bundle"
if [[ -e "$destination" || -L "$destination" ]]; then
  printf 'Output already exists: %s\n' "$destination" >&2
  exit 1
fi

stage="$(mktemp -d /tmp/rcc-package.XXXXXX)"
trap 'rm -rf -- "$stage"' EXIT

target=x86_64-unknown-linux-musl
cd "$repo"
build_dir="${CARGO_TARGET_DIR:-$repo/target}"
cargo build --release --locked --target "$target" --target-dir "$build_dir"

binary="$build_dir/$target/release/rcc"
elf_info="$(readelf -l -d "$binary")"
if grep -E 'INTERP|\(NEEDED\)' <<< "$elf_info"; then
  printf 'Expected a statically linked release binary.\n' >&2
  exit 1
fi

rust_docs="$(rustc --print sysroot)/share/doc/rust"
install -d -m 0755 "$stage/$bundle/bin" "$stage/$bundle/include" \
  "$stage/$bundle/licenses"
install -m 0755 "$binary" "$stage/$bundle/bin/rcc"
install -m 0644 include/*.h "$stage/$bundle/include/"
install -m 0644 LICENSE "$stage/$bundle/"
install -m 0644 "$rust_docs/COPYRIGHT-library.html" "$stage/$bundle/"
install -m 0644 "$rust_docs"/licenses/*.txt "$stage/$bundle/licenses/"

publish="$(mktemp -d "$output/.rcc-package.XXXXXX")"
trap 'rm -rf -- "$stage" "$publish"' EXIT
tar --sort=name --owner=0 --group=0 --numeric-owner \
  -C "$stage" -czf "$publish/$bundle.tar.gz" "$bundle"
(
  cd "$publish"
  sha256sum "$bundle.tar.gz" > SHA256SUMS
)
chmod 0755 "$publish"
mv -T -- "$publish" "$destination"
printf '%s\n' "$destination"
