#!/bin/bash
set -euo pipefail

if [[ $# -ne 1 ]]; then
  printf 'Usage: bash %s /path/to/prepared/sqlite-3.45.3\n' "$0" >&2
  exit 1
fi

cd "$1"
./testfixture test/veryquick.test | tee veryquick-rcc.log
grep -F '0 errors out of 318400 tests' veryquick-rcc.log
