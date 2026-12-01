CC ?= cc
CFLAGS ?= -O2 -Wall -Wextra

atlasfactor: atlasfactor.c
	$(CC) $(CFLAGS) -o $@ $< -lm

.PHONY: bench challenges clean
bench: atlasfactor
	./atlasfactor --bench --samples 200

challenges: atlasfactor
	./atlasfactor --challenges ../challenges.txt

clean:
	rm -f atlasfactor
