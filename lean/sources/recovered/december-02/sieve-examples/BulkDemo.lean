import Sieve.BulkPolynomial

/-!
The same signed polynomial input as the recorded Python benchmark. All
coefficients are listed in increasing degree order. The constructor checks the
antidifference identity and prepares a complete period before returning a plan.
-/

open CertifiedSieve

def benchmarkPlan : Option BulkPolynomial.Plan :=
  BulkPolynomial.build
    [29, -17, 0, 3, 0, -4, 1]
    [7, 1, 3, 0, 2]
    [0, 104, -15, 25, -15, 6]
    15 1009

-- Exact million-term prefix: some 396431119922365377271218639.
#eval benchmarkPlan.map (fun plan => BulkPolynomial.query plan 1000000)

-- An interval uses a start and a LENGTH: [100,107).
#eval benchmarkPlan.map (fun plan => BulkPolynomial.queryInterval plan 100 7)

-- An incorrect coefficient certificate is rejected before preparing the table.
#eval (BulkPolynomial.build [1, 2] [1] [0, 2] 1 7).isSome
