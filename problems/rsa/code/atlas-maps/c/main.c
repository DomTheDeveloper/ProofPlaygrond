/* CLI for the C factoring engine. Mirrors `python factor_portfolio.py`-style use. */
#include "factor.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void usage(const char *p) {
    fprintf(stderr,
        "usage: %s N [--weak] [--strong] [--seconds S] [--seed K]\n"
        "            [--trial-bound B] [--ecm-b1 B] [--ecm-b2 B] [--ecm-curves C]\n"
        "  N: decimal, or 0x-prefixed hex, integer >= 2\n"
        "  --weak   : fast red-flag screen a secure RSA modulus does not trip\n"
        "  --strong : maximum-effort bounded preset\n", p);
}

int main(int argc, char **argv) {
    if (argc < 2) { usage(argv[0]); return 2; }
    mpz_t N; mpz_init(N);
    int base = 10;
    const char *ns = argv[1];
    if (ns[0] == '0' && (ns[1] == 'x' || ns[1] == 'X')) { base = 16; ns += 2; }
    if (mpz_set_str(N, ns, base) != 0 || mpz_cmp_ui(N, 2) < 0) {
        fprintf(stderr, "error: N must be an integer >= 2\n"); mpz_clear(N); return 2;
    }
    fe_options o; fe_default_options(&o);
    int weak = 0;
    for (int i = 2; i < argc; ++i) {
        if (!strcmp(argv[i], "--weak")) weak = 1;
        else if (!strcmp(argv[i], "--strong")) fe_strong_options(&o);
        else if (!strcmp(argv[i], "--seconds") && i+1 < argc) o.seconds = atof(argv[++i]);
        else if (!strcmp(argv[i], "--seed") && i+1 < argc) o.seed = strtoul(argv[++i], NULL, 10);
        else if (!strcmp(argv[i], "--trial-bound") && i+1 < argc) o.trial_bound = strtoul(argv[++i], NULL, 10);
        else if (!strcmp(argv[i], "--ecm-b1") && i+1 < argc) o.ecm_b1 = strtoul(argv[++i], NULL, 10);
        else if (!strcmp(argv[i], "--ecm-b2") && i+1 < argc) o.ecm_b2 = strtoul(argv[++i], NULL, 10);
        else if (!strcmp(argv[i], "--ecm-curves") && i+1 < argc) o.ecm_curves = atoi(argv[++i]);
        else { fprintf(stderr, "unknown argument: %s\n", argv[i]); usage(argv[0]); mpz_clear(N); return 2; }
    }

    if (weak) {
        fe_weak w; fe_weakness_scan(N, &w);
        gmp_printf("N            = %Zd\n", N);
        printf("appears_weak = %s  (%.3f s)\n", w.appears_weak ? "true" : "false", w.seconds);
        if (w.n_findings) for (int i = 0; i < w.n_findings; ++i) printf("  [%s]\n", w.findings[i]);
        else printf("  no weakness found at this scan level (consistent with a secure modulus)\n");
        mpz_clear(N); return 0;
    }

    fe_result r; fe_factor(N, &o, &r);
    gmp_printf("N        = %Zd\n", N);
    printf("factored = ");
    if (r.n_factors == 0) printf("(none)");
    else {
        /* print as p1 * p2 * ... with exponents collapsed */
        for (size_t i = 0; i < r.n_factors; ) {
            size_t j = i; while (j < r.n_factors && !strcmp(r.factors[j], r.factors[i])) ++j;
            printf("%s%s", (i ? " * " : ""), r.factors[i]);
            if (j - i > 1) printf("^%zu", j - i);
            i = j;
        }
    }
    if (strcmp(r.remaining, "1") != 0) printf("%s[%s unfactored]", r.n_factors ? " * " : "", r.remaining);
    printf("\n");
    printf("complete = %s  (%.3f s)  method=%s\n", r.complete ? "true" : "false", r.seconds, r.method);
    fe_result_clear(&r);
    mpz_clear(N);
    return r.complete ? 0 : 1;
}
