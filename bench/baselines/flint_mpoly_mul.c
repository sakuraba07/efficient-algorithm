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
 * With INT=1 in the environment the coefficients are integers and fmpz_mpoly_mul is timed
 * (algorithm name "default_int", modulus column 0). pow and pearce are the same polynomials over
 * the integers; rand draws coefficients from [-2^30, 2^30] without zero. eval_check is then the
 * value modulo the NTT prime.
 * With FLINT_DEFAULT_ONLY=1 in the environment only nmod_mpoly_mul (FLINT's own choice) is run.
 * eval_check is h evaluated at a fixed pseudo-random point (to cross-check implementations).
 */
#include <flint/flint.h>
#include <flint/fmpz.h>
#include <flint/fmpz_mpoly.h>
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

static void random_poly_int(fmpz_mpoly_t f, slong nvars, slong deg, slong terms, ulong *seed,
                            const fmpz_mpoly_ctx_t ctx)
{
    ulong *exp = flint_malloc(nvars * sizeof(ulong));
    fmpz_mpoly_zero(f, ctx);
    for (slong t = 0; t < terms; t++)
    {
        slong left = deg;
        for (slong i = 0; i < nvars; i++)
        {
            ulong e = splitmix(seed) % (ulong) (left + 1);
            if (splitmix(seed) % 2) e = e / 2;
            exp[i] = e;
            left -= e;
        }
        slong c = (slong) (splitmix(seed) % (UWORD(1) << 31)) - (WORD(1) << 30);
        if (c >= 0) c += 1;
        fmpz_mpoly_push_term_si_ui(f, c, exp, ctx);
    }
    fmpz_mpoly_sort_terms(f, ctx);
    fmpz_mpoly_combine_like_terms(f, ctx);
    flint_free(exp);
}

/* The integer variant: same families over Z, timed with fmpz_mpoly_mul. */
static int main_int(const char *family, slong nvars, slong k, int threads, ulong seed, slong terms)
{
    fmpz_mpoly_ctx_t ctx;
    fmpz_mpoly_t f, g, h, x;
    fmpz_mpoly_ctx_init(ctx, nvars, ORD_LEX);
    fmpz_mpoly_init(f, ctx);
    fmpz_mpoly_init(g, ctx);
    fmpz_mpoly_init(h, ctx);
    fmpz_mpoly_init(x, ctx);
    if (!strcmp(family, "pow"))
    {
        fmpz_mpoly_one(g, ctx);
        for (slong i = 0; i < nvars; i++)
        {
            fmpz_mpoly_gen(x, i, ctx);
            fmpz_mpoly_add(g, g, x, ctx);
        }
        if (!fmpz_mpoly_pow_ui(f, g, k, ctx)) return 1;
        fmpz_mpoly_add_ui(g, f, 1, ctx);
    }
    else if (!strcmp(family, "pearce"))
    {
        const char *vars[5] = {"x", "y", "z", "t", "u"};
        if (nvars != 5) { fprintf(stderr, "pearce needs NVARS = 5\n"); return 1; }
        fmpz_mpoly_set_str_pretty(x, "1+x+y+2*z^2+3*t^3+5*u^5", vars, ctx);
        if (!fmpz_mpoly_pow_ui(f, x, k, ctx)) return 1;
        fmpz_mpoly_set_str_pretty(x, "1+u+t+2*z^2+3*y^3+5*x^5", vars, ctx);
        if (!fmpz_mpoly_pow_ui(g, x, k, ctx)) return 1;
    }
    else
    {
        random_poly_int(f, nvars, k, terms, &seed, ctx);
        random_poly_int(g, nvars, k, terms, &seed, ctx);
    }
    double t0 = now();
    fmpz_mpoly_mul(h, f, g, ctx);
    double t1 = now();

    /* checksum: h modulo the NTT prime at the fixed point */
    nmod_mpoly_ctx_t pctx;
    nmod_mpoly_t hp;
    nmod_mpoly_ctx_init(pctx, nvars, ORD_LEX, DEFAULT_PRIME);
    nmod_mpoly_init(hp, pctx);
    ulong *exp = flint_malloc(nvars * sizeof(ulong));
    fmpz_t c;
    fmpz_init(c);
    slong max_bits = 0;
    for (slong i = 0; i < fmpz_mpoly_length(h, ctx); i++)
    {
        fmpz_mpoly_get_term_coeff_fmpz(c, h, i, ctx);
        fmpz_mpoly_get_term_exp_ui(exp, h, i, ctx);
        if ((slong) fmpz_bits(c) > max_bits) max_bits = fmpz_bits(c);
        nmod_mpoly_push_term_ui_ui(hp, fmpz_fdiv_ui(c, DEFAULT_PRIME), exp, pctx);
    }
    nmod_mpoly_sort_terms(hp, pctx);
    nmod_mpoly_combine_like_terms(hp, pctx);
    ulong *pt = flint_malloc(nvars * sizeof(ulong));
    ulong s = 12345;
    for (slong i = 0; i < nvars; i++) pt[i] = splitmix(&s) % DEFAULT_PRIME;
    ulong ev = nmod_mpoly_evaluate_all_ui(hp, pt, pctx);
    printf("%s,%ld,%ld,%d,%ld,%ld,%ld,%s,%.4f,%lu,%d\n", family, (long) nvars, (long) k, threads,
           (long) fmpz_mpoly_length(f, ctx), (long) fmpz_mpoly_length(g, ctx),
           (long) fmpz_mpoly_length(h, ctx), "default_int", t1 - t0, (unsigned long) ev, 0);
    printf("# coefficient bits of the product: %ld\n", (long) max_bits);
    return 0;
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
    if (getenv("INT") != NULL) return main_int(family, nvars, k, threads, seed, terms);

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
