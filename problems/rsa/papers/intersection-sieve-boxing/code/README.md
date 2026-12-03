# Reproduce intersection sieve boxing

From this directory run the commands below with Python 3 and SymPy. The large fixture generator uses a C compiler and GMP. The ordinary fixture mode sets the leading bit of each probable prime and rejects products of the wrong length. The benchmark computes the box bounds from the public product, then checks the answers against the factors used to generate it.

```sh
python verify_certificates.py
python intersection_sieve.py 511919 --address --record 5 6400 36 --record 17 6238 20
python intersection_sieve.py 511919 --address --record 5 6400 36 --record 5 2373 2
cc -O2 ../../../sawtooth-search/code/condensed/fixtures.c -lgmp -o /tmp/isb-fixtures
/tmp/isb-fixtures --ordinary > /tmp/isb-pairs.txt
python benchmark_boxing.py < /tmp/isb-pairs.txt
python compare_single.py < /tmp/isb-pairs.txt
```

The first solver example counts admissible factor residues and searches sawtooth boxes. The second joins a cubic relation to an independent rational square. Both recover factors 271 and 1889 at sawtooth address 41674. The class certificates are derived and checked in `cubic_relation_fixture.py`. Equal classes and ordinary congruences of squares are supported. Production GNFS relation collection is external to this package.

Run `intersection_sieve.py N` without records to use the public geometric search, or add `--equal-width` when the equal factor bit-length promise holds and the product bit length is even. Use `--max-boxes` to set the search budget. An exhausted search returns `unresolved`. Factor pairs are verified by exact multiplication. For large factors, SymPy's primality validation has the probable-prime semantics of `isprime`. The optional `--address` adds two exact prime counts and may cost much more than checking the factors.

`benchmark_boxing.py` measures separate projections, their independent intersection, the common pair, and exact completion. Counts at intermediate stages conservatively retain deferred cases. `compare_single.py` uses identical boxes to time an exact one-strip comparison and the two-strip join. Its large positive controls receive the box containing the factor. The seeded random probe check enumerates candidate primes and tests them individually.

To check the Lean module from the repository's `lean/` directory, run `lake env lean -DwarningAsError=true Research/IntersectionSieveBoxing.lean`. The paper distinguishes the machine-checked results from the written analytic and probabilistic proofs.
