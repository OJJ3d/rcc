#ifndef _LIMITS_H
#define _LIMITS_H

/* Prefer the system <limits.h> when hosted headers are available so that
   glibc/POSIX limits (PATH_MAX, IOV_MAX, ...) and compiler macros match. */
#if defined(__has_include_next)
#  if __has_include_next(<limits.h>)
#    include_next <limits.h>
#  endif
#endif

#ifndef CHAR_BIT
#define CHAR_BIT 8
#endif

#ifndef __SCHAR_MAX__
#define __SCHAR_MAX__ 127
#endif
#ifndef __UCHAR_MAX__
#define __UCHAR_MAX__ 255U
#endif
#ifndef __SHRT_MAX__
#define __SHRT_MAX__ 32767
#endif
#ifndef __USHRT_MAX__
#define __USHRT_MAX__ 65535U
#endif
#ifndef __INT_MAX__
#define __INT_MAX__ 2147483647
#endif
#ifndef __UINT_MAX__
#define __UINT_MAX__ 4294967295U
#endif
#ifndef __LONG_MAX__
#if defined(__LP64__) || defined(__x86_64__) || defined(__amd64__)
#define __LONG_MAX__ 9223372036854775807L
#else
#define __LONG_MAX__ 2147483647L
#endif
#endif
#ifndef __ULONG_MAX__
#if defined(__LP64__) || defined(__x86_64__) || defined(__amd64__)
#define __ULONG_MAX__ 18446744073709551615UL
#else
#define __ULONG_MAX__ 4294967295UL
#endif
#endif
#ifndef __LONG_LONG_MAX__
#define __LONG_LONG_MAX__ 9223372036854775807LL
#endif
#ifndef __ULONG_LONG_MAX__
#define __ULONG_LONG_MAX__ 18446744073709551615ULL
#endif
#ifndef __CHAR_MAX__
#define __CHAR_MAX__ 127
#endif

#ifndef SCHAR_MIN
#define SCHAR_MIN (-__SCHAR_MAX__ - 1)
#endif
#ifndef SCHAR_MAX
#define SCHAR_MAX __SCHAR_MAX__
#endif
#ifndef UCHAR_MAX
#define UCHAR_MAX __UCHAR_MAX__
#endif
#ifndef CHAR_MIN
#define CHAR_MIN (-__SCHAR_MAX__ - 1)
#endif
#ifndef CHAR_MAX
#define CHAR_MAX __CHAR_MAX__
#endif
#ifndef SHRT_MIN
#define SHRT_MIN (-__SHRT_MAX__ - 1)
#endif
#ifndef SHRT_MAX
#define SHRT_MAX __SHRT_MAX__
#endif
#ifndef USHRT_MAX
#define USHRT_MAX __USHRT_MAX__
#endif
#ifndef INT_MIN
#define INT_MIN (-__INT_MAX__ - 1)
#endif
#ifndef INT_MAX
#define INT_MAX __INT_MAX__
#endif
#ifndef UINT_MAX
#define UINT_MAX __UINT_MAX__
#endif
#ifndef LONG_MIN
#define LONG_MIN (-__LONG_MAX__ - 1L)
#endif
#ifndef LONG_MAX
#define LONG_MAX __LONG_MAX__
#endif
#ifndef ULONG_MAX
#define ULONG_MAX __ULONG_MAX__
#endif
#ifndef LLONG_MIN
#define LLONG_MIN (-__LONG_LONG_MAX__ - 1LL)
#endif
#ifndef LLONG_MAX
#define LLONG_MAX __LONG_LONG_MAX__
#endif
#ifndef ULLONG_MAX
#define ULLONG_MAX __ULONG_LONG_MAX__
#endif

#ifndef LONG_LONG_MIN
#define LONG_LONG_MIN LLONG_MIN
#endif
#ifndef LONG_LONG_MAX
#define LONG_LONG_MAX LLONG_MAX
#endif
#ifndef ULONG_LONG_MAX
#define ULONG_LONG_MAX ULLONG_MAX
#endif
#ifndef MB_LEN_MAX
#define MB_LEN_MAX 16
#endif

/* POSIX limits commonly required even in strict-ANSI translation units. */
#ifndef PATH_MAX
#define PATH_MAX 4096
#endif
#ifndef NAME_MAX
#define NAME_MAX 255
#endif
#ifndef IOV_MAX
#define IOV_MAX 1024
#endif
#ifndef PIPE_BUF
#define PIPE_BUF 4096
#endif
#ifndef ARG_MAX
#define ARG_MAX 131072
#endif
#ifndef OPEN_MAX
#define OPEN_MAX 1024
#endif
#ifndef SSIZE_MAX
#define SSIZE_MAX LONG_MAX
#endif
#ifndef LOGIN_NAME_MAX
#define LOGIN_NAME_MAX 256
#endif
#ifndef HOST_NAME_MAX
#define HOST_NAME_MAX 64
#endif
#ifndef TTY_NAME_MAX
#define TTY_NAME_MAX 32
#endif

#endif
