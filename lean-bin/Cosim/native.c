/* Linux AArch64 one-instruction runner. The only executable test bytes are
 * the ELF slices, runner calibration probes and BRK landing pads in
 * sites.S. No JIT, writable code or ptrace. The first signal return installs
 * the input, the second captures the result and resumes this program. */
#define _GNU_SOURCE
#include <asm/sigcontext.h>
#include <inttypes.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ucontext.h>
#include <unistd.h>

#if !defined(__aarch64__) || !defined(__AARCH64EL__)
#error "requires little-endian AArch64"
#endif

struct site {
    const uint32_t *entry;
    uint32_t address, word;
    int base, index, is_ret;
};
#include "sites.h"

enum { N = 1024 };
struct regs {
    uint64_t x[31], sp, pc, nzcv, q[64];
};
struct snapshot {
    struct regs regs;
    unsigned char mem[N];
};
struct record {
    uint64_t site, iteration, word, base;
    struct snapshot before, after;
};
_Static_assert(sizeof(struct record) == 3648, "unexpected padding");
static _Alignas(64) unsigned char arena[N];
static _Alignas(16) unsigned char sig_stack[256 * 1024];
static struct record sample;
static struct regs resume;
static volatile sig_atomic_t phase;

struct vectors {
    struct fpsimd_context *fp;
    struct sve_context *sve;
};

static void scan_records(struct vectors *v, unsigned char *p, size_t n, int extra) {
    while (n >= sizeof(struct _aarch64_ctx)) {
        struct _aarch64_ctx *r = (struct _aarch64_ctx *)p;
        if (r->magic == 0 && r->size == 0) return;
        if (!r->size || r->size > n || (r->size & 15)) _exit(70);
        if (r->magic == FPSIMD_MAGIC && r->size >= sizeof(struct fpsimd_context))
            v->fp = (struct fpsimd_context *)r;
        if (r->magic == SVE_MAGIC && r->size >= sizeof(struct sve_context)) {
            struct sve_context *s = (struct sve_context *)r;
            if (sve_vl_valid(s->vl) && r->size >= SVE_SIG_CONTEXT_SIZE(sve_vq_from_vl(s->vl)))
                v->sve = s;
        }
        if (r->magic == EXTRA_MAGIC && !extra && r->size >= sizeof(struct extra_context)) {
            struct extra_context *e = (struct extra_context *)r;
            scan_records(v, (unsigned char *)(uintptr_t)e->datap, e->size, 1);
        }
        p += r->size;
        n -= r->size;
    }
    _exit(71);
}

static void trap(int sig, siginfo_t *info, void *opaque) {
    (void)sig; (void)info;
    mcontext_t *m = &((ucontext_t *)opaque)->uc_mcontext;
    struct vectors v = {0};
    scan_records(&v, m->__reserved, sizeof m->__reserved, 0);
    if (!v.fp || (phase != 1 && phase != 2)) _exit(72);
    struct regs *dst = phase == 1 ? &resume : &sample.after.regs;
    const struct regs *src = phase == 1 ? &sample.before.regs : &resume;
    memcpy(dst->x, m->regs, sizeof dst->x);
    dst->sp = m->sp;
    dst->pc = m->pc + (phase == 1 ? 4 : 0);
    dst->nzcv = (m->pstate >> 28) & 15;
    memcpy(dst->q, v.fp->vregs, sizeof dst->q);
    memcpy(m->regs, src->x, sizeof m->regs);
    m->sp = src->sp;
    m->pc = src->pc;
    m->pstate = (m->pstate & ~(UINT64_C(15) << 28)) | (src->nzcv << 28);
    memcpy(v.fp->vregs, src->q, sizeof src->q);
    /* With live SVE registers Linux restores the low Q lanes from Z. */
    if (v.sve) {
        unsigned vq = sve_vq_from_vl(v.sve->vl);
        for (unsigned i = 0; i < 32; ++i) {
            void *lane = (unsigned char *)v.sve + SVE_SIG_ZREG_OFFSET(vq, i);
            memcpy(lane, &src->q[2*i], 16);
        }
    }
    phase++;
}

static uint64_t random_word(void) {
    static uint64_t x = UINT64_C(0x243f6a8885a308d3);
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    return x * UINT64_C(0x2545f4914f6cdd1d);
}

static uint64_t value(unsigned round, unsigned reg) {
    static const uint64_t edge[] = {
        0, 1, UINT64_MAX, UINT64_MAX - 1, 2, 63, 64, INT64_MAX,
        UINT64_C(1) << 63, (UINT64_C(1) << 63) + 1, 0x7fffffff, 0x80000000,
        UINT32_MAX, UINT64_C(1) << 32, UINT64_C(0xaaaaaaaaaaaaaaaa), UINT64_C(0x5555555555555555)
    };
    if (round < 16) return edge[round];
    if (round < 32) return edge[(round + reg) % 16];
    return random_word();
}

static void run(const struct site *s, unsigned iteration) {
    struct regs *in = &sample.before.regs;
    sample.base = (uintptr_t)arena;
    sample.word = s->word;
    sample.site = s->address;
    sample.iteration = iteration;
    in->pc = (uintptr_t)s->entry;
    in->sp = sample.base + 384;
    in->nzcv = iteration % 16; /* all conditions, including HI, LS and NE */
    for (unsigned i = 0; i < 31; ++i) in->x[i] = value(iteration, i);
    for (unsigned i = 0; i < 64; ++i) in->q[i] = value(iteration, i + 1);
    for (unsigned i = 0; i < N; i += 8) {
        uint64_t a = random_word();
        memcpy(arena + i, &a, 8);
    }
    if (s->base >= 0 && s->base < 31) {
        /* Aligned and unaligned data, even when the register sum wraps. */
        uint64_t a = sample.base + 128 + (iteration % 16);
        if (s->index >= 0) a -= in->x[s->index];
        in->x[s->base] = a;
    }
    if (s->is_ret) in->x[30] = in->pc + 12;
    memcpy(sample.before.mem, arena, N);
    phase = 1;
    __asm__ volatile("brk #0x447" ::: "memory");
    if (phase != 3) _exit(73);
    phase = 0;
    memcpy(sample.after.mem, arena, N);
}

/* The AAPCS64 lowering of this 32-byte aggregate uses the x8 return
 * buffer proved for the Rust function. Call an exact copy of the linked
 * range, not a fresh compilation of SHA-256. */
struct chaining { uint32_t h[8]; };
extern struct chaining compress_entry(const struct chaining *, const unsigned char *,
                                      size_t, size_t);

static int digests(void) {
    const struct chaining initial = {{0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
                                      0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19}};
    size_t count = sizeof answers / sizeof *answers;
    for (size_t i = 0; i < count; ++i) {
        const struct answer *v = &answers[i];
        struct chaining state = initial;
        if (v->off >= v->len || v->len > sizeof v->bytes || (v->len - v->off) % 64) return 1;
        for (size_t off = v->off; off < v->len; off += 64) {
            struct chaining out = compress_entry(&state, v->bytes, v->len, off);
            state = out;
        }
        if (memcmp(state.h, v->digest, sizeof state.h)) {
            fprintf(stderr, "SHA-256 digest mismatch at vector %zu\n", i);
            return 1;
        }
    }
    fprintf(stderr, "linked compression + schedule: %zu digests agree with hashlib\n", count);
    return 0;
}

/* Runner calibration, NOT part of the ELF inventory. The compiled slice has
 * neither a shift-immediate 63 nor pre/post-index writeback. Before trusting
 * the two-signal register/memory capture, exercise both explicitly. */
extern const uint32_t probes[];
__asm__(".pushsection .text\n"
        ".balign 4\n"
        "probes:\n"
        "adds x4, x1, x2, lsl #0\n"
        "brk #0x448\n"
        "adds x4, x1, x2, lsl #63\n"
        "brk #0x448\n"
        "ldr x6, [x5], #8\n"
        "brk #0x448\n"
        "str x2, [x5, #8]!\n"
        "brk #0x448\n"
        ".popsection\n");

static int calibrate(void) {
    struct site s = { probes, 0, 0, -1, -1, 0 };
    run(&s, 8); /* INT64_MIN + INT64_MIN = 0, Z C V */
    if (sample.after.regs.x[4] != 0 || sample.after.regs.nzcv != 7) return 1;
    s.entry += 2;
    run(&s, 2); /* -1 + (-1 << 63) = INT64_MAX, C V */
    if (sample.after.regs.x[4] != INT64_MAX || sample.after.regs.nzcv != 3) return 2;
    s.entry += 2;
    s.base = 5;
    run(&s, 0);
    uint64_t expected;
    memcpy(&expected, sample.before.mem + 128, 8);
    if (sample.after.regs.x[5] != sample.base + 136 ||
        sample.after.regs.x[6] != expected ||
        memcmp(sample.before.mem, sample.after.mem, N)) return 3;
    s.entry += 2;
    run(&s, 0);
    memcpy(sample.before.mem + 136, &sample.before.regs.x[2], 8);
    if (sample.after.regs.x[5] != sample.base + 136 ||
        memcmp(sample.before.mem, sample.after.mem, N)) return 4;
    return 0;
}

int main(int argc, char **argv) {
    unsigned count = argc == 2 ? (unsigned)strtoul(argv[1], NULL, 10) : 0;
    if (count < 32 || count > 4096) return 2;
    stack_t stack = { .ss_sp = sig_stack, .ss_size = sizeof sig_stack };
    struct sigaction action = { .sa_sigaction = trap, .sa_flags = SA_SIGINFO | SA_ONSTACK };
    sigemptyset(&action.sa_mask);
    if (sigaltstack(&stack, NULL) || sigaction(SIGTRAP, &action, NULL)) {
        perror("install trap handler");
        return 1;
    }
    if (digests()) return 1;
    int error = calibrate();
    if (error) {
        fprintf(stderr, "runner calibration failed at probe %d\n", error);
        return 1;
    }
    fputs("runner calibration: carry, shifts 0/63 and post/pre-index writeback passed\n", stderr);
    for (size_t i = 0; i < sizeof sites / sizeof *sites; ++i) {
        if (*sites[i].entry != sites[i].word) {
            fprintf(stderr, "assembler mismatch at 0x%x\n", sites[i].address);
            return 1;
        }
        for (unsigned j = 0; j < count; ++j) {
            run(&sites[i], j);
            if (fwrite(&sample, sizeof sample, 1, stdout) != 1) return 1;
        }
    }
    return fflush(stdout) == 0 ? 0 : 1;
}
