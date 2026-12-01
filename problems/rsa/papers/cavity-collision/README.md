# Batched collision certificates

Read [the complete mathematical paper](paper.md). Build on LP64 Linux with GMP headers and C11; Python controls use SymPy.

    for f in interval reuse geometric; do gcc -O3 -Wall -Wextra -Werror -std=c11 "$f.c" -lgmp -o "$f"; done
    python3 verify.py

The arithmetic program accepts N L B stride. The reusable program accepts N B Q followed by Q rows L stride. The weighted program accepts N base a b K B. B is a power of two up to 65536. The standalone hilo_product.py wrapper accepts a declared domain and scale-unit budgets. All EMPTY claims are scoped; LIMIT/UNKNOWN is not exclusion. A proper factor from any arithmetic step is globally verified. The reported benchmark times are finite local tests, not general factoring claims.

The accompanying conversation archive contains all individual measured windows, original verification scripts, and classical probe logs. No RSA-280 factor was recovered. No changes to the default solve portfolio.
