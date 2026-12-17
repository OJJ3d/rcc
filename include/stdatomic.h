/* Minimal C11 <stdatomic.h> implemented on __atomic_* builtins. */
#ifndef _STDATOMIC_H
#define _STDATOMIC_H

#include <stddef.h>
#include <stdint.h>

typedef _Atomic(_Bool) atomic_bool;
typedef _Atomic(char) atomic_char;
typedef _Atomic(signed char) atomic_schar;
typedef _Atomic(unsigned char) atomic_uchar;
typedef _Atomic(short) atomic_short;
typedef _Atomic(unsigned short) atomic_ushort;
typedef _Atomic(int) atomic_int;
typedef _Atomic(unsigned int) atomic_uint;
typedef _Atomic(long) atomic_long;
typedef _Atomic(unsigned long) atomic_ulong;
typedef _Atomic(long long) atomic_llong;
typedef _Atomic(unsigned long long) atomic_ullong;
typedef _Atomic(intmax_t) atomic_intmax_t;
typedef _Atomic(uintmax_t) atomic_uintmax_t;
typedef _Atomic(size_t) atomic_size_t;
typedef _Atomic(ptrdiff_t) atomic_ptrdiff_t;
typedef _Atomic(intptr_t) atomic_intptr_t;
typedef _Atomic(uintptr_t) atomic_uintptr_t;
typedef _Atomic(void *) atomic_void_p;
typedef _Atomic(int_least8_t) atomic_int_least8_t;
typedef _Atomic(uint_least8_t) atomic_uint_least8_t;
typedef _Atomic(int_least16_t) atomic_int_least16_t;
typedef _Atomic(uint_least16_t) atomic_uint_least16_t;
typedef _Atomic(int_least32_t) atomic_int_least32_t;
typedef _Atomic(uint_least32_t) atomic_uint_least32_t;
typedef _Atomic(int_least64_t) atomic_int_least64_t;
typedef _Atomic(uint_least64_t) atomic_uint_least64_t;
typedef _Atomic(int_fast8_t) atomic_int_fast8_t;
typedef _Atomic(uint_fast8_t) atomic_uint_fast8_t;
typedef _Atomic(int_fast16_t) atomic_int_fast16_t;
typedef _Atomic(uint_fast16_t) atomic_uint_fast16_t;
typedef _Atomic(int_fast32_t) atomic_int_fast32_t;
typedef _Atomic(uint_fast32_t) atomic_uint_fast32_t;
typedef _Atomic(int_fast64_t) atomic_int_fast64_t;
typedef _Atomic(uint_fast64_t) atomic_uint_fast64_t;
typedef _Atomic(uint_least16_t) atomic_char16_t;
typedef _Atomic(uint_least32_t) atomic_char32_t;
typedef _Atomic(wchar_t) atomic_wchar_t;

typedef struct atomic_flag { int _Value; } atomic_flag;
#define ATOMIC_FLAG_INIT { 0 }
#define ATOMIC_VAR_INIT(value) (value)

#define atomic_init(obj, value) \
  do { *(obj) = (value); } while (0)
#define atomic_load_explicit(obj, order) __atomic_load_n((obj), (order))
#define atomic_load(obj) atomic_load_explicit((obj), __ATOMIC_SEQ_CST)
#define atomic_store_explicit(obj, desired, order) __atomic_store_n((obj), (desired), (order))
#define atomic_store(obj, desired) atomic_store_explicit((obj), (desired), __ATOMIC_SEQ_CST)
#define atomic_exchange_explicit(obj, desired, order) __atomic_exchange_n((obj), (desired), (order))
#define atomic_exchange(obj, desired) atomic_exchange_explicit((obj), (desired), __ATOMIC_SEQ_CST)
#define atomic_compare_exchange_strong_explicit(obj, expected, desired, succ, fail) \
  __atomic_compare_exchange_n((obj), (expected), (desired), 0, (succ), (fail))
#define atomic_compare_exchange_weak_explicit(obj, expected, desired, succ, fail) \
  __atomic_compare_exchange_n((obj), (expected), (desired), 1, (succ), (fail))
#define atomic_compare_exchange_strong(obj, expected, desired) \
  atomic_compare_exchange_strong_explicit((obj), (expected), (desired), __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST)
#define atomic_compare_exchange_weak(obj, expected, desired) \
  atomic_compare_exchange_weak_explicit((obj), (expected), (desired), __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST)

#define atomic_fetch_add_explicit(obj, operand, order) __atomic_fetch_add((obj), (operand), (order))
#define atomic_fetch_sub_explicit(obj, operand, order) __atomic_fetch_sub((obj), (operand), (order))
#define atomic_fetch_or_explicit(obj, operand, order) __atomic_fetch_or((obj), (operand), (order))
#define atomic_fetch_xor_explicit(obj, operand, order) __atomic_fetch_xor((obj), (operand), (order))
#define atomic_fetch_and_explicit(obj, operand, order) __atomic_fetch_and((obj), (operand), (order))
#define atomic_fetch_add(obj, operand) atomic_fetch_add_explicit((obj), (operand), __ATOMIC_SEQ_CST)
#define atomic_fetch_sub(obj, operand) atomic_fetch_sub_explicit((obj), (operand), __ATOMIC_SEQ_CST)
#define atomic_fetch_or(obj, operand) atomic_fetch_or_explicit((obj), (operand), __ATOMIC_SEQ_CST)
#define atomic_fetch_xor(obj, operand) atomic_fetch_xor_explicit((obj), (operand), __ATOMIC_SEQ_CST)
#define atomic_fetch_and(obj, operand) atomic_fetch_and_explicit((obj), (operand), __ATOMIC_SEQ_CST)

#define atomic_thread_fence(order) __atomic_thread_fence(order)
#define atomic_signal_fence(order) __atomic_signal_fence(order)
#define atomic_is_lock_free(obj) __atomic_is_lock_free(sizeof(*(obj)))
#define atomic_flag_test_and_set_explicit(obj, order) __atomic_exchange_n(&(obj)->_Value, 1, (order))
#define atomic_flag_test_and_set(obj) atomic_flag_test_and_set_explicit((obj), __ATOMIC_SEQ_CST)
#define atomic_flag_clear_explicit(obj, order) __atomic_store_n(&(obj)->_Value, 0, (order))
#define atomic_flag_clear(obj) atomic_flag_clear_explicit((obj), __ATOMIC_SEQ_CST)

#endif
