# What can be classified about every sieve?

A certificate criterion and a decision procedure for arbitrary generator programs are different mathematical questions.

**Complete finite-output criterion.** Fix any N and any finite run of any program producing residues. The one-gcd decoder decides whether a residue of that run has a proper gcd with N. For a known squarefree N, the Boolean closure of its local zero tests separates prime factors precisely into their distinct signature classes. The program can compute the corresponding products without first knowing those primes. A new test has mathematical value exactly when it refines a class that was previously indistinguishable.

**No total automatic classifier of arbitrary inexpensive generators.** Even the family F of integers 3q with q>3 prime suffices. Take any Turing machine M and compile a generator with the following bounded procedure on input N. It simulates M on blank input for bitlength(N) steps, then returns the residue 3 if the simulation halted and 1 otherwise. The simulation is polynomial time in the input length; M is fixed as part of the program. The generator succeeds on at least one member of F exactly when M eventually halts. If M halts after t steps, the unboundedness of primes supplies an input of bit length at least t. A decider for even a single success over F would therefore decide the halting problem.

Reversing the outputs, returning 1 on a halt and 3 otherwise, gives a generator that succeeds for **every** member of F exactly when M never halts. A total decision procedure labeling arbitrary bounded generators as universally successful on F would decide nonhalting. The argument uses unbounded input lengths; a fixed finite interval can be exhausted.

This limits automatic discovery across unrestricted program descriptions. It does not obstruct explicit proofs for particular generators, finite parameterized classes, or the search for a general factoring algorithm. The paper's block sieve supplies one unconditional construction, and the exponent-divisor family supplies a full criterion with low testing cost under a stated hypothesis.
