# Bounded checks of reversible prime multiplication

By Dom the Developer.

This C++17 verifier constructs the complete finite permutation for every operand
width from 2 through 10. Its promised inputs are **distinct primes `p > q`**, both
below `2^n`. It enumerates the primes and multiplies all eligible known pairs
forward before constructing the inverse table. It is a construction verifier,
not an algorithmic demonstration of fast recovery from a previously unknown
large semiprime.

## Reproduce

On Linux, with Python 3 and a C++17-capable `g++`, run:

```sh
python3 run_checks.py
```

The runner compiles `verify_graph.cpp` with `-O2 -Wall -Wextra -Werror`, executes a
fresh verifier process for each width, and writes `results.json` and
`results.csv`. The ignored `.build/` directory contains the local executable;
no executable needs to be published. The verifier accepts only widths 2 through
10. Its checks use exceptions rather than assertions, so `NDEBUG` cannot disable
them. The output records the compiler, platform, compile command, and source
SHA-256. Durations and memory observations can differ on a rerun.

## Construction and checks

For `b = 2^n`, the required edge is `b*p + q -> p*q`. The verifier checks that each
edge strictly decreases the numeric state and that products are distinct. It
closes every maximal chain, fixes the unused states, and exchanges the outputs
on unused inputs 0 and 1 if the resulting permutation is odd. It then constructs
the full inverse table.

The checks cover:

- Both inverse identities on **every** one of the `4^n` words.
- The required forward multiplication and reverse packed-pair recovery for
  every descending distinct prime pair.
- Independent trial-division primality checks on each decoded factor.
- Even permutation parity computed independently by a complete cycle census.
- The separate two-leaf relation: every composite product root has precisely
  two edges, one to each of its distinct prime factors. Prime vertices have no
  outgoing edges in this relation. This is separate from the permutation,
  whose inverse returns one packed pair in one abstract transition.

The recorded run passes **21,488 width-specific prime-pair cases** and
**1,398,096 width-specific word cases**. Numeric values can recur at different
widths. At width 10 alone there are 172 primes, 14,706 promised pairs, and
1,048,576 words. These finite checks support implementation correctness; the
universal theorem rests on the mathematical proof.

The original ascending-pair checker admitted squares. This verifier deliberately
uses the requested `p > q` convention and excludes squares, so its pair counts
are `m*(m-1)/2` rather than `m*(m+1)/2`, and the separate prime-leaf graph has
`m*(m-1)` edges rather than `m^2`.

## Timing definitions

All durations are elapsed `steady_clock` nanoseconds. Every graph is completely
constructed before its queries are timed.

| Field | Included work |
| --- | --- |
| `setup_prime_enumeration_ns` | Sieve initialization, prime enumeration, and creation of the prime list. |
| `build_all_tables_ns` | Allocation and initialization of construction tables, enumeration and multiplication of every known pair, explicit two-leaf edge creation, chain completion, parity adjustment, and construction of the full inverse table. Builder sanity checks are included. |
| `verify_all_states_and_pairs_ns` | Both inverse identities on every state, independent cycle-parity verification, every promised input/output check, factor primality checks, and verification of the two-leaf relation. |
| `hot_lookup_batch_ns` | Repeated inverse-table reads, splitting each packed result, and a checksum, over at least one million queries. Every queried product was used to construct the table. |
| `hot_lookup_queries` | Exact denominator for the batch timing. Dividing batch nanoseconds by this field gives the measured hot-table nanoseconds per query. |

The query loop uses volatile table reads to retain a memory access per query. It
uses the same finite keys repeatedly, so cache behavior is favorable. It is not
a cold-storage benchmark, and the batch-average time is not a worst-case latency
bound. Nanosecond-scale query timings should not be extrapolated to unconstructed
tables at cryptographic widths. The flat arrays here use 32-bit entries only
because the experiment is explicitly limited to 20-bit states.

An illustrative first-answer accounting includes setup, construction, one query,
and verification. A batch amortization can divide the one-time setup and build
cost by its query count. Neither accounting may omit the exponential table
construction and storage when describing this method's scalability.

## Storage definitions

| Field | Meaning |
| --- | --- |
| `inverse_table_payload_bytes` | Allocated vector capacity for the inverse table alone. |
| `forward_plus_inverse_payload_bytes` | Combined capacities of the forward and inverse permutation tables. |
| `two_leaf_relation_payload_bytes` | Capacity of the separate explicit `(root, leaf)` edge vector. |
| `all_owned_vector_capacities_bytes` | Sum of capacities times element sizes for every vector: prime mask/list, required-edge array, forward/inverse tables, image mask, known-pair fixtures, two-leaf edges, and parity-verification mask. |
| `executable_vm_hwm_kib_linux` | Linux `/proc/self/status` `VmHWM`, the high-water resident set for the current executable address space, including runtime/code and allocator effects. |
| `process_peak_rss_kib_linux` | Linux `getrusage(RUSAGE_SELF).ru_maxrss`. This can retain a launcher high-water mark across `exec`, so it is reported separately from `VmHWM`. |

Vector capacity accounting excludes allocator metadata, vector objects, stack,
code, and shared libraries. The two memory measures therefore answer different
questions. At width 10, the recorded inverse table alone occupies 4,194,304 bytes,
the forward and inverse tables occupy 8,388,608 bytes, and all owned vector
capacities sum to 15,152,704 bytes.

The theorem's **zero extra abstract data bits** describes the moving `2n`-bit
word. It does not describe this verifier's storage use. This implementation
materializes `4^n` states and uses exponential construction memory.

## Scope

There is no GNFS benchmark in this directory and no measured speedup over a
factoring implementation. No 1024-bit or larger product is tested. Success on a
product already included in construction is table retrieval, not an independent
blind factorization. The written proof and any Lean formalization have their own
verification status; this finite executable does not certify a universal runtime
bound or a uniform polynomial-size reversible circuit family.
