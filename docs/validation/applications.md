# Application validation

These runs used different local rcc builds and application configurations. They do not certify every result on the release binary.

| Application | Result | Evidence |
| --- | --- | --- |
| SQLite 3.45.3 | The Tcl `veryquick` suite reported **0 errors out of 318,400 tests** with `testfixture` built using rcc. | [Complete test output, gzip](evidence/sqlite-veryquick.log.gz), [fixture replay script](evidence/sqlite-veryquick.sh) |
| SQLite 3.46.1 | An rcc-built amalgamation opened a database, created a table, inserted rows, and returned both rows. | [Recorded smoke test](../../README.md#correctness-and-benchmarks) |
| PostgreSQL 16.4 | The local build used rcc as `CC`. The core SQL regression schedule reported **216/216 passed**. | [Build metadata and test output](evidence/postgresql-16.4.txt) |
| FFmpeg 6.1 | `ffmpeg` encoded and `ffprobe` decoded five FFV1 frames in a Matroska stream. The rcc FATE log lists 1,478 distinct tests and 12 explicit failures. | [Build options and FATE failures](evidence/ffmpeg-6.1.txt) |
| QEMU 9.0.0 | Linked all three system emulator targets. Each initialized a paused machine, answered QMP, and exited cleanly. | [Build and QMP startup results](evidence/qemu-9.0.0-build.txt), [separate guest execution with stock QEMU](../../README.md#qemu-guest-tests) |

The SQLite run configured Tcl 8.6 support with `./configure --enable-tcl --with-tcl=… CC=gcc BCC=gcc CFLAGS=-O0`. The fixture build then used rcc for the tested C code and GCC for host-side generators. The published output preserves the test results and replaces local host and work paths. The replay script expects that fixture to be built already.

The FFmpeg build used local compatibility headers and disabled assembly, optional dependency autodetection, networking, and `ffplay`. A GCC control logged 1,487 distinct FATE tests and no explicit failures. The logs cover different test sets.
