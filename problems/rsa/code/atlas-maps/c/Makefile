# C factoring engine. Requires GMP (libgmp-dev: provides gmp.h and -lgmp).
CC      ?= cc
CFLAGS  ?= -O2 -Wall -Wextra -std=c11
LDLIBS  ?= -lgmp

all: factor

factor: main.c factor.c factor.h
	$(CC) $(CFLAGS) -o $@ main.c factor.c $(LDLIBS)

# Cross-validate against the known-factor bank and report a C-vs-Python speedup.
check: factor
	python3 crosscheck.py

clean:
	rm -f factor

.PHONY: all check clean
