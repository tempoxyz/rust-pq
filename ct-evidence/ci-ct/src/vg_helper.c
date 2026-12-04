#include <stddef.h>
#include <valgrind/memcheck.h>

void tc_poison(const void *addr, size_t len) {
    VALGRIND_MAKE_MEM_UNDEFINED(addr, len);
}

void tc_unpoison(const void *addr, size_t len) {
    VALGRIND_MAKE_MEM_DEFINED(addr, len);
}

int tc_running_on_valgrind(void) {
    return RUNNING_ON_VALGRIND;
}
