CC ?= cc
CFLAGS ?= -O2 -std=c11 -Wall -Wextra -Wpedantic
LDLIBS ?= -lgmp

all: candidate_location budget_window

candidate_location: main.o candidate_location.o
	$(CC) $(LDFLAGS) -o $@ $^ $(LDLIBS)

check_candidate_location: check.o candidate_location.o
	$(CC) $(LDFLAGS) -o $@ $^ $(LDLIBS)

check_limits: check_limits.o candidate_location.o
	$(CC) $(LDFLAGS) -o $@ $^ $(LDLIBS)

budget_window: budget_window.c
	$(CC) $(CFLAGS) $(LDFLAGS) -o $@ $< $(LDLIBS)

main.o candidate_location.o check.o check_limits.o: candidate_location.h

check: check_candidate_location check_limits budget_window
	./check_candidate_location
	./check_limits
	./budget_window --check

clean:
	rm -f candidate_location check_candidate_location check_limits budget_window *.o

.PHONY: all check clean
