CC ?= cc
CFLAGS ?= -O2 -Wall -Wextra

atlasfactor_gmp: factor.c
	$(CC) $(CFLAGS) -o atlasfactor_gmp factor.c -lgmp

check: atlasfactor_gmp
	python3 check_c_factor.py

clean:
	rm -f atlasfactor_gmp

.PHONY: check clean
