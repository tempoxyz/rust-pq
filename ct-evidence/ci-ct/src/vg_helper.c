#include <stddef.h>
#include <valgrind/memcheck.h>

#if defined(__aarch64__) && defined(__linux__)
#include <sys/auxv.h>

/* Direct glibc internal alias for getauxval, avoiding dlsym during early init. */
extern unsigned long __getauxval(unsigned long type);

/* Valgrind 3.22 on aarch64 lacks decoder support for ARMv8.2 SHA-512/SHA-3
 * instructions (added in Valgrind 3.24/3.28) and leaves HWCAP_SHA3/SHA512
 * exposed in AT_HWCAP. Mask HWCAP_CPUID (1<<11), HWCAP_SHA3 (1<<17), and
 * HWCAP_SHA512 (1<<21) when running under Valgrind so runtime detection falls
 * back for SHA-512/SHA-3 while keeping NEON and ARMv8.0 SHA-256 checks active. */
unsigned long getauxval(unsigned long type) {
    unsigned long val = __getauxval(type);
    if (type == AT_HWCAP && RUNNING_ON_VALGRIND) {
        val &= ~((1UL << 11) | (1UL << 17) | (1UL << 21));
    }
    return val;
}
#endif

void tc_poison(const void *addr, size_t len) {
    VALGRIND_MAKE_MEM_UNDEFINED(addr, len);
}

void tc_unpoison(const void *addr, size_t len) {
    VALGRIND_MAKE_MEM_DEFINED(addr, len);
}

int tc_running_on_valgrind(void) {
    return RUNNING_ON_VALGRIND;
}
