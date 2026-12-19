# SQLite smoke test and workload

The published validation on December 19, 2026 used rcc at [`126cf23`](https://github.com/OJJ3d/rcc/commit/126cf23) on x86-64 Linux under WSL, on an AMD Ryzen 9 8940HX with GCC 15.2.0.

In the SQLite 3.46.1 smoke test, rcc compiled `sqlite3.c` at `-O2`. The C driver opened the database, created a table, inserted two rows, and printed:

```text
libversion=3.46.1
id=1;name=alice;val=1.5
id=2;name=bob;val=2.25
```

A separate benchmark compiled the SQLite 3.46.0 amalgamation at `-O0` and `-O2`. Each executable ran the same SQL workload, including a 100,000-row table, aggregates, sorts, indexes, joins, updates, and deletes.

| Compiler | `-O0` elapsed | `-O2` elapsed | `-O0` peak RSS | `-O2` peak RSS | `-O0` size | `-O2` size |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| GCC 15.2.0 | 1.69 s | 0.43 s | 7.9 MB | 7.6 MB | 1,668,160 bytes | 1,448,096 bytes |
| rcc | 3.56 s | 1.84 s | 13.8 MB | 9.2 MB | 8,476,200 bytes | 2,756,304 bytes |

Both compiler builds passed the benchmark's five crash checks. The timings are one wall-clock run per binary and optimization level. They do not establish a repeatable speed ratio.
