# GCC C torture

**7,557 of 7,714 jobs passed (97.96%)** on December 19, 2026, using the compiler at [`126cf23`](https://github.com/OJJ3d/rcc/commit/126cf23).

| Result | Jobs |
| --- | ---: |
| Pass | 7,557 |
| Build error | 103 |
| Nonzero exit | 50 |
| Timeout | 4 |

[Complete per-job results](evidence/gcc-torture.tsv) · [Replay harness](evidence/gcc-torture.py) · [GCC test revision `b450cd3fd`](https://github.com/gcc-mirror/gcc/tree/b450cd3fd/gcc/testsuite/gcc.c-torture)

The harness ran the top-level C files in `execute`, `compile`, `execute/ieee`, and `execute/builtins` at `-O0` and `-O2`. It excluded the builtins `*-lib.c` helper files as standalone jobs and linked them with their drivers. Compile-only jobs passed if they produced an object; the rest had to compile, link, and exit 0.

The harness is not DejaGnu. It forwards only `-std=...` and `-lm` from matched option directives for executable jobs. It does not interpret target selectors, expected failures, or other annotations. Build and run time limits were 90 and 10 seconds, respectively. The result should be quoted with this scope, not compared directly to projects that used different test selections.

```sh
python3 docs/validation/evidence/gcc-torture.py \
	/path/to/rcc /path/to/rcc/include /path/to/gcc/gcc/testsuite/gcc.c-torture \
	./torture-replay
```
