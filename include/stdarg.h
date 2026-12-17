#ifndef _STDARG_H
#define _STDARG_H

#if defined(__x86_64__) || defined(__amd64__)
typedef __builtin_va_list va_list;
#elif defined(__i386__)
typedef __builtin_va_list va_list;
#else
typedef __builtin_va_list va_list;
typedef __builtin_va_list __gnuc_va_list;
#endif

#define va_start(ap, ...) __builtin_va_start(ap, ##__VA_ARGS__)
#define va_arg(ap, type) __builtin_va_arg(ap, type)
#define va_end(ap) __builtin_va_end(ap)
#define va_copy(dest, src) __builtin_va_copy(dest, src)

#endif
