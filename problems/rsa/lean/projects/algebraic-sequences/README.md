# Algebraic sequences and conditional residue lifts: a narrow Lean companion

By **Dom the Developer**.

This companion contains compiled proofs for precisely specified parts of the
sequence and transport work. It uses **Lean 4.35.0 and its bundled `Std`**.
There is no mathlib dependency and no external package requirement.
There are **44 theorems**: 18 about cutoff sequences and geometric segments,
7 about supplied-word XOR transport, 11 about product residues, and 8 about
conditional higher-precision residue identities. The three earlier Lean
source files are copied unchanged from the round16 companion.

## Formalized statements

`CutoffSequence.lean` proves:

- A prefix product is one before its first unit-valued indicator and zero
  thereafter, under explicit hypotheses about that first indicator.
- For the divisibility indicator and an explicitly assumed least nontrivial
  divisor `q`, the one-indexed prefix product equals `if k < q then 1 else 0`
  for `k >= 1`.
- The first zero is at `q`, the preceding term is one, and the finite sum
  extracts `q` when its stated endpoint satisfies `q <= M`.
- The sum of a zero-indexed run of ones through `M` is `min r M`.
- The one-to-zero transition is unique, and the explicit run encoders
  `q - 1` and `r + 1` are inverse on their stated domains.
- Natural-number geometric segments satisfy the successor update,
  concatenation formula, subtraction-free telescoping identity, and
  evaluation at one.

`GraphTransport.lean` proves elementary identities for supplied natural-number
bit words and masks:

- Applying the same XOR mask twice restores the original word.
- XOR by a fixed mask is injective.
- A shared mask carries `(p,q)` to `(p',q')` exactly when
  `p XOR q = p' XOR q'`.
- XOR of values below `2^b` remains below `2^b`. This concerns representation
  in at most `b` bits, including leading zeros; it does not preserve an exact
  nonzero bit length without additional hypotheses.

`ProductResidues.lean` proves general natural-number residue constraints.
For odd `p` and `q`, it establishes all three equivalences:

| Product residue | Equivalent operand relation |
| --- | --- |
| `(p * q) % 4 = 3` | `p % 4 != q % 4` |
| `(p * q) % 8 = 5` | `p % 4 = q % 4` and `p % 8 != q % 8` |
| `(p * q) % 8 = 1` | `p % 8 = q % 8` |

It also proves the exact low-three-bit identity, where `^^^` is Lean's
natural-number XOR:

```text
(p % 8) ^^^ (q % 8) = (p * q) % 8 - 1
(p ^^^ q) % 8       = (p * q) % 8 - 1
```

The connection to the second form uses `Nat.xor_mod_two_pow`, already
available in bundled `Std`. The odd product has a positive residue modulo
eight, so the displayed natural-number subtraction does not underflow.

The remaining results give the possible residues of an odd number modulo
four and eight, characterize an odd product as having two odd operands,
and establish three implications whose only hypothesis is one of the
displayed product residues. Those implications derive the oddness of both
operands as well as the associated residue relation. No primality,
distinctness, or width hypothesis is needed for these congruence statements.

For distinct odd operands, their familiar informal bit interpretation is
that the least significant differing bit has zero-based position one, two,
or at least three in the three respective table rows. The Lean proofs
establish the congruences and the low-three-bit XOR identity; bit positions
and graph joining layers are outside their formalized scope. Product
residues constrain the operands without determining their values.

`ProductResidueLifts.lean` adds eight theorems. Two enumerate the possible
odd residues modulo 16 and 32. Four prove these two conditional identities,
each in an operand-residue form and a full-XOR form:

| Product condition | Exact low-XOR identity |
| --- | --- |
| `(p * q) % 8 = 3` or `(p * q) % 8 = 5` | `(p XOR q) % 16 = (p * q) % 16 - 1` |
| `(p * q) % 16 = 3` or `(p * q) % 16 = 13` | `(p XOR q) % 32 = (p * q) % 32 - 1` |

Those forms assume odd operands. The final two theorems derive oddness from
the product condition itself, so their only hypotheses are the displayed
product conditions. They hold for arbitrary natural operands satisfying
those conditions; primality, distinctness, and equal bit width are not
needed. The positive odd product residues make the natural subtraction
non-underflowing.

The proofs split the finite odd operand residues and use
`Nat.xor_mod_two_pow` to connect residue XOR to full XOR. They are uniform
in the magnitude of the operands. The first identity determines four low
XOR bits on its stated classes; the second determines five low XOR bits on
its more restrictive classes, in both cases including the known zero low
bit. Neither identity is asserted for all odd product residues.

These are positive conditional refinements of the unconditional modulo-8
identity. They do not establish a lift to every precision, a general
residue-classification theorem, an efficient construction of factor labels,
or any graph or factor recovery procedure. They also do not establish a
new join-coordinate conclusion in the product-residue-one branch.

## Explicit limits

The least-divisor property is a visible hypothesis, not an axiom declaration
or a hidden procedure for discovering that divisor. The formalization does
not yet derive this property from distinct-prime factorization, prove the
square-root endpoint bound, or identify the scalar indicator with the
constant coefficient of a polynomial remainder.

The geometric segment lemmas are evaluated over natural numbers. They are
not a formalization of the whole rational-function or formal-power-series
discussion. The XOR lemmas do not formalize graph isomorphism, path counts,
or construction of arithmetic labels from a product. The product-residue
lemmas do not construct a route, recover factors, or determine unspecified
higher operand bits.

The interpolation sequence, recurrence of interpolating polynomials,
fixed-polynomial classification, and bit-complexity analysis remain outside
this companion. No claim is made that the entire paper is formalized, that
a fast factorization theorem is proved, or that a recovery implementation
is supplied.

## Reproduce

With the pinned toolchain available, run from this directory:

```bash
lake build
```

After `lake build` has built the local dependency, the sources can also
be checked directly (`ProductResidueLifts` imports `ProductResidues`):

```bash
lean CutoffSequence.lean
lean GraphTransport.lean
lean ProductResidues.lean
lake env lean ProductResidueLifts.lean
```

The source files print the axiom dependencies of every stated theorem.
The recorded checks report only the ordinary Lean axioms `propext`,
`Classical.choice`, and `Quot.sound`; some statements use only a subset.
No `sorry`, `admit`, `sorryAx`, new axiom declaration, or native-decide
shortcut is used. The proof terms are checked by Lean's kernel.

`verification.json` records the compiler version, exact local tool path,
source hashes, theorem inventory, exit codes, and observed dependencies.
The accompanying logs contain the actual compiler output. Generated
`.lake` build products are excluded from version control.
