/* Baseline: FLINT sparse multivariate multiplication over a word-size prime field.
 *
 * Usage: flint_mpoly_mul FAMILY NVARS K [THREADS] [SEED] [TERMS]
 *   FAMILY = pow    : f = (1 + x1 + ... + xv)^K,           g = f + 1
 *   FAMILY = pearce : f = (1 + x + y + 2z^2 + 3t^3 + 5u^5)^K, g = (1 + u + t + 2z^2 + 3y^3 + 5x^5)^K
 *                     (the sparse 5-variable benchmark of Monagan and Pearce; NVARS must be 5)
 *   FAMILY = rand   : f, g = TERMS random monomials of total degree <= K
 * Prints one CSV line per algorithm:
 *   family,nvars,k,threads,len_f,len_g,len_h,algorithm,seconds,eval_check,modulus
 * With MODULUS=p in the environment the coefficients are taken modulo the prime p instead of the
 * NTT prime of crates/sparsemul.
 * With FLINT_DEFAULT_ONLY=1 in the environment only nmod_mpoly_mul (FLINT's own choice) is run.
 * eval_check is h evaluated at a fixed pseudo-random point (to cross-check implementations).
 */
#include <flint/flint.h>
#include <flint/nmod_mpoly.h>
#include <flint/ulong_extras.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define DEFAULT_PRIME UWORD(4611615649683210241) /* (2^18 - 1) * 2^46 + 1, same as crates/sparsemul */

static ulong PRIME = DEFAULT_PRIME;

static double now(void)
{
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + 1e-9 * ts.tv_nsec;
}

static ulong splitmix(ulong *s)
{
    ulong z = (*s += UWORD(0x9E3779B97F4A7C15));
    z = (z ^ (z >> 30)) * UWORD(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27)) * UWORD(0x94D049BB133111EB);
    return z ^ (z >> 31);
}

static void random_poly(nmod_mpoly_t f, slong nvars, slong deg, slong terms, ulong *seed,
                        const nmod_mpoly_ctx_t ctx)
{
    ulong *exp = flint_malloc(nvars * sizeof(ulong));
    nmod_mpoly_zero(f, ctx);
    for (slong t = 0; t < terms; t++)
    {
        /* uniform-ish exponent vector with total degree <= deg */
        slong left = deg;
        for (slong i = 0; i < nvars; i++)
        {
            ulong e = splitmix(seed) % (ulong) (left + 1);
            if (splitmix(seed) % 2) e = e / 2;
            exp[i] = e;
            left -= e;
        }
        nmod_mpoly_push_term_ui_ui(f, 1 + splitmix(seed) % (PRIME - 1), exp, ctx);
    }
    nmod_mpoly_sort_terms(f, ctx);
    nmod_mpoly_combine_like_terms(f, ctx);
    flint_free(exp);
}

int main(int argc, char **argv)
{
    if (argc < 4)
    {
        fprintf(stderr, "usage: %s FAMILY NVARS K [THREADS] [SEED] [TERMS]\n", argv[0]);
        return 1;
    }
    const char *family = argv[1];
    slong nvars = atol(argv[2]);
    slong k = atol(argv[3]);
    int threads = argc > 4 ? atoi(argv[4]) : 1;
    ulong seed = argc > 5 ? strtoull(argv[5], NULL, 10) : 1;
    slong terms = argc > 6 ? atol(argv[6]) : 10000;

    if (getenv("MODULUS") != NULL) PRIME = strtoull(getenv("MODULUS"), NULL, 10);
    flint_set_num_threads(threads);

    nmod_mpoly_ctx_t ctx;
    nmod_mpoly_t f, g, h, x;
    nmod_mpoly_ctx_init(ctx, nvars, ORD_LEX, PRIME);
    nmod_mpoly_init(f, ctx);
    nmod_mpoly_init(g, ctx);
    nmod_mpoly_init(h, ctx);
    nmod_mpoly_init(x, ctx);

    if (!strcmp(family, "pow"))
    {
        nmod_mpoly_one(g, ctx);
        for (slong i = 0; i < nvars; i++)
        {
            nmod_mpoly_gen(x, i, ctx);
            nmod_mpoly_add(g, g, x, ctx);
        }
        nmod_mpoly_pow_ui(f, g, k, ctx);
        nmod_mpoly_add_ui(g, f, 1, ctx);
    }
    else if (!strcmp(family, "pearce"))
    {
        const char *vars[5] = {"x", "y", "z", "t", "u"};
        if (nvars != 5) { fprintf(stderr, "pearce needs NVARS = 5\n"); return 1; }
        nmod_mpoly_set_str_pretty(x, "1+x+y+2*z^2+3*t^3+5*u^5", vars, ctx);
        nmod_mpoly_pow_ui(f, x, k, ctx);
        nmod_mpoly_set_str_pretty(x, "1+u+t+2*z^2+3*y^3+5*x^5", vars, ctx);
        nmod_mpoly_pow_ui(g, x, k, ctx);
    }
    else
    {
        random_poly(f, nvars, k, terms, &seed, ctx);
        random_poly(g, nvars, k, terms, &seed, ctx);
    }

    /* fixed evaluation point */
    ulong *pt = flint_malloc(nvars * sizeof(ulong));
    ulong s = 12345;
    for (slong i = 0; i < nvars; i++) pt[i] = splitmix(&s) % PRIME;

    const char *names[3] = {"default", "johnson", "heap_threaded"};
    int only_default = getenv("FLINT_DEFAULT_ONLY") != NULL;
    for (int a = 0; a < (only_default ? 1 : 3); a++)
    {
        if (a == 1 && threads > 1) continue; /* johnson is single-threaded */
        double t0 = now();
        if (a == 0) nmod_mpoly_mul(h, f, g, ctx);
        if (a == 1) nmod_mpoly_mul_johnson(h, f, g, ctx);
        if (a == 2) nmod_mpoly_mul_heap_threaded(h, f, g, ctx);
        double t1 = now();
        ulong ev = nmod_mpoly_evaluate_all_ui(h, pt, ctx);
        printf("%s,%ld,%ld,%d,%ld,%ld,%ld,%s,%.4f,%lu,%lu\n", family, (long) nvars, (long) k, threads,
               (long) nmod_mpoly_length(f, ctx), (long) nmod_mpoly_length(g, ctx),
               (long) nmod_mpoly_length(h, ctx), names[a], t1 - t0, (unsigned long) ev, (unsigned long) PRIME);
        fflush(stdout);
    }
    return 0;
}
