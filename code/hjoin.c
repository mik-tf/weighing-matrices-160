// Chunked 4-way linear-hash join: find p<=q, r<=s with h_p+h_q+h_r+h_s == T (mod 2^64).
// Pairs are split by the low B bits of h_p+h_q (additive mod 2^B): chunk c is matched
// against chunk (T-c) mod 2^B with an open-addressing table. OpenMP over chunks.
// usage: hjoin hfile(raw uint64) T(decimal) B threads  -> prints "HIT p q r s"
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>
static uint64_t *h; static long N; static int B; static uint64_t MASK, T;
static long *bstart, *bidx;
typedef struct { uint64_t key; uint32_t p, q; } Ent;
static long chunk_pairs(int c, long *buf_cnt) {
  long n = 0; long NB = 1L << B;
  for (long a = 0; a < NB; a++) { long b2 = (c - a) & MASK; if (a > b2) continue;
    long na = bstart[a+1]-bstart[a], nb = bstart[b2+1]-bstart[b2];
    n += (a == b2) ? na*(na+1)/2 : na*nb; }
  *buf_cnt = n; return n;
}
#define FOR_PAIRS(c, BODY) { long NB = 1L << B; for (long a = 0; a < NB; a++) { long b2 = ((c) - a) & MASK; if (a > b2) continue; \
  for (long i = bstart[a]; i < bstart[a+1]; i++) { long j0 = (a == b2) ? i : bstart[b2]; \
    for (long j = j0; j < bstart[b2+1]; j++) { uint32_t p = (uint32_t)bidx[i], q = (uint32_t)bidx[j]; uint64_t key = h[p] + h[q]; BODY } } } }
int main(int argc, char **argv) {
  FILE *f = fopen(argv[1], "rb"); fseek(f, 0, SEEK_END); N = ftell(f) / 8; rewind(f);
  h = malloc(N * 8); if (fread(h, 8, N, f) != (size_t)N) return 1; fclose(f);
  T = strtoull(argv[2], 0, 10); B = atoi(argv[3]); int th = atoi(argv[4]); omp_set_num_threads(th);
  MASK = (1ULL << B) - 1; long NB = 1L << B;
  bstart = calloc(NB + 1, sizeof(long)); bidx = malloc(N * sizeof(long));
  for (long i = 0; i < N; i++) bstart[(h[i] & MASK) + 1]++;
  for (long a = 0; a < NB; a++) bstart[a+1] += bstart[a];
  long *fill = malloc(NB * sizeof(long)); memcpy(fill, bstart, NB * sizeof(long));
  for (long i = 0; i < N; i++) bidx[fill[h[i] & MASK]++] = i;
  long hits = 0, done = 0;
  fprintf(stderr, "N=%ld B=%d\n", N, B);
  #pragma omp parallel for schedule(dynamic,1) reduction(+:hits)
  for (long c = 0; c < NB; c++) {
    long c2 = (long)((T - (uint64_t)c) & MASK); if (c > c2) continue;
    long n1; chunk_pairs((int)c, &n1); long cap = 1; while (cap < 2 * n1 + 2) cap <<= 1;
    Ent *tab = malloc(cap * sizeof(Ent)); uint64_t cm = cap - 1;
    for (long i = 0; i < cap; i++) tab[i].key = 0, tab[i].p = 0xffffffffu;
    FOR_PAIRS(c, { uint64_t s = (key * 0x9E3779B97F4A7C15ULL) >> 20 & cm; while (tab[s].p != 0xffffffffu) s = (s + 1) & cm;
      tab[s].key = key; tab[s].p = p; tab[s].q = q; })
    FOR_PAIRS(c2, { uint64_t want = T - key; uint64_t s = (want * 0x9E3779B97F4A7C15ULL) >> 20 & cm;
      while (tab[s].p != 0xffffffffu) { if (tab[s].key == want) { hits++;
        #pragma omp critical
        { printf("HIT %u %u %u %u\n", tab[s].p, tab[s].q, p, q); fflush(stdout); } }
        s = (s + 1) & cm; } })
    free(tab);
    #pragma omp atomic
    done++;
  }
  fprintf(stderr, "done hits=%ld\n", hits);
  return 0;
}
