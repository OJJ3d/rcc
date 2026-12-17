#ifndef _STDDEF_H
#define _STDDEF_H

#ifndef __SIZE_TYPE__
#if defined(__x86_64__) || defined(__amd64__)
#define __SIZE_TYPE__ long unsigned int
#elif defined(__i386__)
#define __SIZE_TYPE__ unsigned int
#else
#define __SIZE_TYPE__ long unsigned int
#endif
#endif
#ifndef __PTRDIFF_TYPE__
#if defined(__x86_64__) || defined(__amd64__)
#define __PTRDIFF_TYPE__ long int
#elif defined(__i386__)
#define __PTRDIFF_TYPE__ int
#else
#define __PTRDIFF_TYPE__ long int
#endif
#endif
#ifndef __WCHAR_TYPE__
#define __WCHAR_TYPE__ int
#endif
#ifndef __WINT_TYPE__
#define __WINT_TYPE__ unsigned int
#endif

typedef __SIZE_TYPE__ size_t;
typedef __PTRDIFF_TYPE__ ptrdiff_t;
typedef __WCHAR_TYPE__ wchar_t;
typedef __WINT_TYPE__ wint_t;
typedef __builtin_va_list __gnuc_va_list;

typedef union {
    long long __max_align_ll;
    long double __max_align_ld;
} max_align_t;

#ifndef NULL
#define NULL ((void *)0)
#endif

#define offsetof(type, member) __builtin_offsetof(type, member)

#endif
