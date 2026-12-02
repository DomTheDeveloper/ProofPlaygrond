# Independent review of the bounded Fermat kernel

By **Dom the Developer**.

**Result: passed. No kernel changes or correctness defects found.**

Reviewed source: `problems/rsa/code/reverse-route-speed/factor_pair.py`, SHA-256
`a09a9b5ce87b731234e557193c96fa7770a1c5e0bd0a4e5772c2c233de8d33be`.
The source hash is checked before and after the audit. This review contains
no performance measurements, tuning, external inputs, or larger held-out
recovery runs.

## Static wheel

The helper independently constructs all square residues modulo 128 and
checks every entry for all 64 odd target residues and 128 starting residues:

- **8,192 first offsets** reach the first allowed midpoint at or after the
  starting residue, including offset zero when the start is allowed.
- **8,192 positive gaps** reach the first strictly later allowed midpoint.
- Every intervening residue is independently checked as disallowed.
- All **64 complete periodic traversals** visit every allowed residue once
  and return to the corresponding residue one period later.

The independently generated 16,384-byte table exactly matches the embedded
table. Both have SHA-256
`f9cca36e15ff8f8bf4e2d72a3099fadd8bc205fd5c446763bc7c293c34f76aa0`.
The table encodes only arithmetic modulo 128, not factor pairs or test inputs.

## Complete bounded recovery and actual execution traces

Every odd integer `15 <= N < 2^14` was compared with a reference that
enumerates divisors and directly compares the bit lengths of the resulting
factors. The reference uses neither the wheel nor midpoint search formulas.

| Check | Result |
|---|---:|
| Complete input count | 8,185 |
| Returned an exact pair in the equal-width window | 706 |
| Correctly returned `None` | 7,479 |
| Square inputs, all returning `(sqrt(N), sqrt(N))` | 62 |
| Inputs with multiple equal-width factor pairs | 7 |
| Actual traced square tests | 1,968 |
| Actual traced exact-product checks | 706 |

For multiple pairs, the returned pair agrees with the reference's closest
pair, as expected from increasing midpoint order. All 3,397 empty midpoint
windows are handled without a square test.

`sys.settrace` records the actual kernel's midpoint and gap immediately
before each square-root call. Every recorded gap equals `x*x-N` and is
nonnegative. The visited midpoint sequence matches direct enumeration of
the allowed residue condition. All diagnostic square-test, product-check,
terminal, bound, and skipped-midpoint counts agree with these traces.
There are no rejected exact-square hits in the complete tested domain.

## Bounds and exactness review

For a promised pair `p>=q` of common width `n`, the lower smaller-factor
bound is sound: `q>=2^(n-1)` and `p<=2^n-1` imply
`q>=ceil(N/(2^n-1))`; rounding this lower bound up to an odd integer cannot
pass an odd factor. The square-root lower midpoint is exact.

The inclusive upper midpoint bound follows from

\[
N+q_{\rm lo}^2-q_{\rm lo}(p+q)
=(p-q_{\rm lo})(q-q_{\rm lo})\ge0.
\]

Thus every promised factor midpoint lies before the finite stop. This
core inequality is also formalized in `midpoint_stop_bound`.

The wheel cannot exclude an exact square gap. Its positive jumps ensure
strict progress. The update `delta += step*(2*x+step)` uses the old `x`
and preserves `delta=x*x-N` after advancing `x`. Python integer arithmetic
has no fixed-width overflow. A return requires an exact square, ordered
factor bounds, and the explicit exact product equality.

The diagnostic product-check count of zero or one is consistent with these
bounds. If an exact square occurs inside the prescribed interval, its
positive smaller factor is at least `qlo`, so both factors already satisfy
the equal-width bounds and that occurrence returns immediately.

The advertised scope is accurate: returned factors need not be prime, and
`None` excludes only the finite equal-width window. It does not establish
primality of `N` or rule out unequal-width factor pairs. There is no
polynomial-time global factoring claim.

## Reproduction and evidence

Run from the repository root:

```sh
python3 -B problems/rsa/code/reverse-route-speed/audit_factor_pair.py
```

Use `--kernel PATH` to identify a byte-identical copy of the frozen source;
the helper has no target-input argument. The receipt is
[factor-pair-independent-audit.json](factor-pair-independent-audit.json).
Its input and trace digests make the complete bounded audit reproducible.
The helper also checks 26 immediate invalid-input rejections, including the
upper-bound rejection; these are validation checks, not large recovery runs.
