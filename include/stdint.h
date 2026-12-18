#ifndef _STDINT_H
#define _STDINT_H

/* Hosted glibc headers rely on <stdint.h> having pulled in <features.h>
   (as the system stdint.h does via bits/libc-header-start.h). */
#if __STDC_HOSTED__
#  if __has_include(<features.h>)
#    include <features.h>
#  endif
#endif

typedef signed char int8_t;
typedef short int int16_t;
typedef int int32_t;
#if defined(__LP64__) || defined(__x86_64__) || defined(__amd64__)
typedef long int int64_t;
typedef long int intptr_t;
typedef long unsigned int uintptr_t;
typedef long unsigned int uint64_t;
#else
typedef long long int int64_t;
typedef int intptr_t;
typedef unsigned int uintptr_t;
typedef long long unsigned int uint64_t;
#endif
typedef unsigned char uint8_t;
typedef short unsigned int uint16_t;
typedef unsigned int uint32_t;

typedef signed char int_least8_t;
typedef short int int_least16_t;
typedef int int_least32_t;
#if defined(__LP64__) || defined(__x86_64__) || defined(__amd64__)
typedef long int int_least64_t;
#else
typedef long long int int_least64_t;
#endif
typedef unsigned char uint_least8_t;
typedef short unsigned int uint_least16_t;
typedef unsigned int uint_least32_t;
#if defined(__LP64__) || defined(__x86_64__) || defined(__amd64__)
typedef long unsigned int uint_least64_t;
#else
typedef long long unsigned int uint_least64_t;
#endif

typedef signed char int_fast8_t;
typedef long int int_fast16_t;
typedef long int int_fast32_t;
#if defined(__LP64__) || defined(__x86_64__) || defined(__amd64__)
typedef long int int_fast64_t;
typedef long int intmax_t;
typedef long unsigned int uintmax_t;
#else
typedef long long int int_fast64_t;
typedef long long int intmax_t;
typedef long long unsigned int uintmax_t;
#endif
typedef unsigned char uint_fast8_t;
typedef long unsigned int uint_fast16_t;
typedef long unsigned int uint_fast32_t;
#if defined(__LP64__) || defined(__x86_64__) || defined(__amd64__)
typedef long unsigned int uint_fast64_t;
#else
typedef long long unsigned int uint_fast64_t;
#endif

#ifndef SIZE_MAX
#if defined(__LP64__) || defined(__x86_64__) || defined(__amd64__)
#define SIZE_MAX 18446744073709551615UL
#else
#define SIZE_MAX 4294967295U
#endif
#endif
#define UINTPTR_MAX SIZE_MAX
#if defined(__LP64__) || defined(__x86_64__) || defined(__amd64__)
#define INTPTR_MIN (-9223372036854775807L - 1L)
#define INTPTR_MAX 9223372036854775807L
#else
#define INTPTR_MIN (-2147483647 - 1)
#define INTPTR_MAX 2147483647
#endif
#define UINT8_MAX 255U
#define UINT16_MAX 65535U
#define UINT32_MAX 4294967295U
#if defined(__LP64__) || defined(__x86_64__) || defined(__amd64__)
#define UINT64_MAX 18446744073709551615UL
#define INT64_MIN (-9223372036854775807L - 1L)
#define INT64_MAX 9223372036854775807L
#define INTMAX_MIN INT64_MIN
#define INTMAX_MAX INT64_MAX
#define UINTMAX_MAX UINT64_MAX
#else
#define UINT64_MAX 18446744073709551615ULL
#define INT64_MIN (-9223372036854775807LL - 1LL)
#define INT64_MAX 9223372036854775807LL
#define INTMAX_MIN INT64_MIN
#define INTMAX_MAX INT64_MAX
#define UINTMAX_MAX UINT64_MAX
#endif
#define INT8_MIN (-128)
#define INT8_MAX 127
#define INT16_MIN (-32767 - 1)
#define INT16_MAX 32767
#define INT32_MIN (-2147483647 - 1)
#define INT32_MAX 2147483647
#define UINT8_C(c) c
#define UINT16_C(c) c
#define UINT32_C(c) c##U
#if defined(__LP64__) || defined(__x86_64__) || defined(__amd64__)
#define UINT64_C(c) c##UL
#define INT64_C(c) c##L
#define UINTMAX_C(c) c##UL
#define INTMAX_C(c) c##L
#define INTPTR_C(c) c##L
#define UINTPTR_C(c) c##UL
#else
#define UINT64_C(c) c##ULL
#define INT64_C(c) c##LL
#define UINTMAX_C(c) c##ULL
#define INTMAX_C(c) c##LL
#define INTPTR_C(c) c
#define UINTPTR_C(c) c##U
#endif
#define INT8_C(c) c
#define INT16_C(c) c
#define INT32_C(c) c

/* Fast and least-width limits (C99 7.18.2.3). int_fast16/32/64_t are all
   "long" on LP64 and int_fast64_t is "long long" on ILP32. */
#define INT_LEAST8_MIN INT8_MIN
#define INT_LEAST8_MAX INT8_MAX
#define UINT_LEAST8_MAX UINT8_MAX
#define INT_LEAST16_MIN INT16_MIN
#define INT_LEAST16_MAX INT16_MAX
#define UINT_LEAST16_MAX UINT16_MAX
#define INT_LEAST32_MIN INT32_MIN
#define INT_LEAST32_MAX INT32_MAX
#define UINT_LEAST32_MAX UINT32_MAX
#define INT_LEAST64_MIN INT64_MIN
#define INT_LEAST64_MAX INT64_MAX
#define UINT_LEAST64_MAX UINT64_MAX
#define INT_FAST8_MIN INT8_MIN
#define INT_FAST8_MAX INT8_MAX
#define UINT_FAST8_MAX UINT8_MAX
#if defined(__LP64__) || defined(__x86_64__) || defined(__amd64__)
#define INT_FAST16_MIN INTPTR_MIN
#define INT_FAST16_MAX INTPTR_MAX
#define INT_FAST32_MIN INTPTR_MIN
#define INT_FAST32_MAX INTPTR_MAX
#define INT_FAST64_MIN INT64_MIN
#define INT_FAST64_MAX INT64_MAX
#else
#define INT_FAST16_MIN INT32_MIN
#define INT_FAST16_MAX INT32_MAX
#define INT_FAST32_MIN INT32_MIN
#define INT_FAST32_MAX INT32_MAX
#define INT_FAST64_MIN INT64_MIN
#define INT_FAST64_MAX INT64_MAX
#endif
#define UINT_FAST16_MAX UINTPTR_MAX
#define UINT_FAST32_MAX UINTPTR_MAX
#define UINT_FAST64_MAX UINT64_MAX
#define PTRDIFF_MIN INTPTR_MIN
#define PTRDIFF_MAX INTPTR_MAX
#define WCHAR_MIN 0
#define WCHAR_MAX 4294967295U

#define WINT_MIN 0
#define WINT_MAX 4294967295U
#define SIG_ATOMIC_MIN (-2147483647 - 1)
#define SIG_ATOMIC_MAX 2147483647

#endif
