# C factoring engines. Two live here:
#   factor      -- this session's GMP port (ECM/rho/p-1/p+1/Fermat); needs libgmp-dev.
#   atlasfactor -- the parallel session's self-contained (non-GMP) factorizer.
# A third, GMP-based engine from that session is in c/gmp/ (its own Makefile).
CC      ?= cc
CFLAGS  ?= -O2 -Wall -Wextra

all: factor atlasfactor

factor: main.c factor.c factor.h
	$(CC) $(CFLAGS) -std=c11 -o $@ main.c factor.c -lgmp

check: factor
	python3 crosscheck.py

atlasfactor: atlasfactor.c
	$(CC) $(CFLAGS) -o $@ $< -lm

bench: atlasfactor
	./atlasfactor --bench --samples 200

challenges: atlasfactor
	./atlasfactor --challenges ../challenges.txt

clean:
	rm -f factor atlasfactor

.PHONY: all check bench challenges clean
