// getauxval shim for the sha512_hwcap_gate test: report HWCAP_SHA3 (bit 17) and
// clear HWCAP_SHA512 (bit 21), a mask that RustCrypto's dispatcher accepts.
#define _GNU_SOURCE
#include <dlfcn.h>
#include <sys/auxv.h>
unsigned long getauxval(unsigned long type) {
    static unsigned long (*real)(unsigned long);
    if (!real) real = (unsigned long (*)(unsigned long))dlsym(RTLD_NEXT, "getauxval");
    unsigned long v = real(type);
    if (type == AT_HWCAP) { v |= (1UL << 17); v &= ~(1UL << 21); }
    return v;
}
