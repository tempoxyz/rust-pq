/* hash_slh_verify must refuse a malformed signature length, or a context longer than 255
 * bytes, before hashing the message.
 *
 * The message lies in memory mapped with no access, so hashing it faults. Run from bench/:
 *   cc -O2 -Ivendor/slhdsa-c -o /tmp/prehash_reject c/prehash_reject.c \
 *     vendor/slhdsa-c/{sha2_256,sha2_512,sha3_api,sha3_f1600,slh_dsa,slh_prehash,slh_sha2,slh_shake}.c
 *   /tmp/prehash_reject
 */
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include "slh_dsa.h"
#include "slh_param.h"
#include "slh_prehash.h"

static void on_fault(int s)
{
  static const char msg[] =
      "FAIL: hash_slh_verify read the message before refusing a malformed input\n";
  (void)s;
  if (write(2, msg, sizeof(msg) - 1) < 0)
    _exit(1);
  _exit(1);
}

int main(void)
{
  const slh_param_t *prms[] = {
      &slh_dsa_sha2_128s, &slh_dsa_sha2_128f, &slh_dsa_sha2_192s, &slh_dsa_sha2_192f,
      &slh_dsa_sha2_256s, &slh_dsa_sha2_256f, &slh_dsa_shake_128s, &slh_dsa_shake_128f,
      &slh_dsa_shake_192s, &slh_dsa_shake_192f, &slh_dsa_shake_256s, &slh_dsa_shake_256f};
  const char *phs[] = {"SHA2-256", "SHA2-512", "SHAKE-128", "SHAKE-256"};
  const size_t len = (size_t)1 << 30;
  uint8_t pk[64], *sig;
  size_t i, j, k;

  signal(SIGSEGV, on_fault);
  signal(SIGBUS, on_fault);
  uint8_t *m = mmap(NULL, len, PROT_NONE, MAP_PRIVATE | MAP_ANON | MAP_NORESERVE, -1, 0);
  if (m == MAP_FAILED)
    return 2;
  memset(pk, 7, sizeof(pk));
  sig = calloc(1, 50000);
  for (i = 0; i < sizeof(prms) / sizeof(prms[0]); i++)
  {
    size_t n = prms[i]->n, sb = slh_sig_sz(prms[i]);
    size_t lens[] = {n, sb - 1, sb + 1};
    for (j = 0; j < sizeof(phs) / sizeof(phs[0]); j++)
      for (k = 0; k < 3; k++)
        if (hash_slh_verify(m, len, sig, lens[k], (const uint8_t *)"ctx", 3, phs[j], pk, prms[i]))
          return 3;
    for (j = 0; j < sizeof(phs) / sizeof(phs[0]); j++)
      for (k = 256; k <= 300; k += 44)
        if (hash_slh_verify(m, len, sig, sb, sig, k, phs[j], pk, prms[i]))
          return 4;
  }
  puts("ok: every malformed signature length and oversized context refused without reading the message");
  return 0;
}
