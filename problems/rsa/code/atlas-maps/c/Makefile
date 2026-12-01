# C factoring engines. Two live here:
#   factor      -- this session's GMP port (ECM/rho/p-1/p+1/Fermat); needs libgmp-dev.
#   atlasfactor -- the parallel session's self-contained (non-GMP) factorizer.
# A third, GMP-based engine from that session is in c/gmp/ (its own Makefile).
CC      ?= cc
CFLAGS  ?= -O2 -Wall -Wextra
OPENMP  ?= -fopenmp   # parallel ECM curve loop; set OPENMP= to build serial

all: factor atlasfactor

factor: main.c factor.c factor.h
	$(CC) $(CFLAGS) $(OPENMP) -std=c11 -o $@ main.c factor.c -lgmp

ecm_bench: ecm_bench.c factor.c factor.h
	$(CC) $(CFLAGS) $(OPENMP) -std=c11 -o $@ ecm_bench.c factor.c -lgmp

check: factor
	python3 crosscheck.py

# ECM throughput vs thread count (parallel curve loop). Hard composite -> all curves run.
bench-ecm: ecm_bench
	@for t in 1 2 4; do OMP_NUM_THREADS=$$t ./ecm_bench 774539618777632429130573581859451719557459637167 50000 5000000 64; done

atlasfactor: atlasfactor.c
	$(CC) $(CFLAGS) -o $@ $< -lm

bench: atlasfactor
	./atlasfactor --bench --samples 200

challenges: atlasfactor
	./atlasfactor --challenges ../challenges.txt

clean:
	rm -f factor atlasfactor ecm_bench

.PHONY: all check bench bench-ecm challenges clean
