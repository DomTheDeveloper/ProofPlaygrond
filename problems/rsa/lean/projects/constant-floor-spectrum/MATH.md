# The Spectrum theorem — worked proofs for each piece

Setup. `f A B C r = A*r + B + C/r`.  `K R = 4*√R/(√R-1)^2`.  A sum-of-squares form
`(Σ(aᵢp+bᵢq)²)/(pq)` gives `A=Σaᵢ² ≥ 0`, `C=Σbᵢ² ≥ 0`, `B=2Σaᵢbᵢ` with `B² ≤ 4AC`.
Write `t = √R`; since `R > 1`, `t > 1` and `t^2 = R` (`Real.sq_sqrt`, `R ≥ 0`), `t > 0`.

The interface statements are in `Spectrum.lean` (it type-checks). Prove them exactly as stated.

---

## Piece A — `K_two`, `K_two_mem`

`K 2 = 4*√2/(√2-1)^2`.  Using `(√2)^2 = 2` (`Real.sq_sqrt`), `(√2-1)^2 = 3 - 2√2`.
Rationalize: `4√2/(3-2√2) = 4√2·(3+2√2)/((3-2√2)(3+2√2)) = 4√2·(3+2√2)/1 = 12√2 + 16`.
So `K 2 = 16 + 12√2`.  Proof sketch: `unfold K`; let `h : Real.sqrt 2 ^ 2 = 2 :=
Real.sq_sqrt (by norm_num)`; the denominator `(√2-1)^2 ≠ 0` because `√2 ≠ 1` (`√2 > 1`);
`field_simp` then `nlinarith [h, Real.sqrt_nonneg 2]` (or `rw`/`ring_nf` + `nlinarith`).

`K_two_mem`: with `K 2 = 16 + 12√2`, reduce `32 < 16+12√2 < 33` to `4/3 < √2 < 17/12`:
- `4/3 < √2`: `Real.lt_sqrt` (one_le / nonneg form) with `(4/3)^2 = 16/9 < 2`.
- `√2 < 17/12`: `Real.sqrt_lt' (by norm_num : (0:ℝ) < 17/12)` with `2 < (17/12)^2 = 289/144`.
  (Grep Mathlib for the exact current names: `Real.lt_sqrt`, `Real.sqrt_lt'`, `Real.sqrt_lt_sqrt`,
  `Real.sqrt_lt_one`; adjust to whatever this mathlib exposes.)
Then `nlinarith` to finish both bounds.

---

## Piece B — `spectrum_upper`  (the crux)

Let `t = Real.sqrt R`, `ht0 : 0 < t`, `ht1 : 1 < t`, `htR : t^2 = R`.
Let `V = A*t + C/t`.  Key facts (all over `ℝ`, mind `t ≠ 0`):

1. `f A B C (Real.sqrt R) = V + B`   (just `A*t + B + C/t`, regroup).
2. `B ≤ V`.  Because `(A*t + C/t)^2 ≥ 4*(A*t)*(C/t) = 4*A*C ≥ B^2` and `A*t + C/t ≥ 0`,
   so `V ≥ |B| ≥ B`.  Prove with `nlinarith [sq_nonneg (A*t - C/t), hB, mul_pos ht0 ht0, hA, hC]`
   after clearing `/t` (multiply through by `t > 0`), or bound `V - B` directly.
   Hence `f(√R) = V + B ≤ 2V`, and `V ≥ 0`.
3. Endpoint identity (substitute `R = t^2` first, then `field_simp [ne_of_gt ht0]; ring`):
   `f A B C 1 + f A B C R - 2 * f A B C (Real.sqrt R) = (t-1)^2 * V / t`.
   (Check: `f(1)=A+B+C`, `f(R)=A*t^2+B+C/t^2`, `2 f(t)=2(A*t+B+C/t)`; the `B`'s cancel;
   `A`-part `= A(1+t^2-2t)=A(t-1)^2`; `C`-part `= C(1+1/t^2-2/t)=C(t-1)^2/t^2`; sum
   `= (t-1)^2 (A + C/t^2) = (t-1)^2 (A*t + C/t)/t = (t-1)^2 V / t`.)
4. From the hypotheses `he1, heR` (`f(1), f(R) ≤ k+1`) and `hlow` (`k ≤ f(√R) = V+B`):
   `(t-1)^2 * V / t = f(1)+f(R)-2 f(√R) ≤ 2(k+1) - 2k = 2`.
   With `t > 1` so `(t-1)^2 > 0`, `t > 0`: `V ≤ 2*t/(t-1)^2`.
5. Finish: `k ≤ f(√R) = V + B ≤ 2*V ≤ 2 * (2*t/(t-1)^2) = 4*t/(t-1)^2 = K R`.
   (`K R = 4*√R/(√R-1)^2` and `√R = t`.)

Keep everything in terms of `t`; convert `K R` by `show` / `unfold K` and `Real.sqrt` of `R`.

---

## Piece C — `spectrum_realize`  (construction)

`t = Real.sqrt R`, `t > 1`, `t^2 = R`, `t > 0`.  Given `0 ≤ k < K R = 4*t/(t-1)^2`.
Pick a real `c` strictly between `k/(4*t)` and `(k+1)/(1+t)^2`.  This interval is nonempty:
`k/(4t) < (k+1)/(1+t)^2  ⟺  k(1+t)^2 < 4t(k+1)  ⟺  k(t-1)^2 < 4t  ⟺  k < 4t/(t-1)^2 = K R`,
which is `hkK`.  (Use `exists_between` on the inequality `k/(4t) < (k+1)/(1+t)^2`, which you
prove from `hkK` by clearing denominators with `nlinarith`/`div_lt_div_iff`.)  Note `c > 0`.

Take `A := c`, `B := 2*t*c`, `C := t^2*c`.  Then:
- `0 ≤ A`, `0 ≤ C` (c ≥ 0, t^2 ≥ 0).
- `B^2 ≤ 4*A*C`: in fact equality `(2tc)^2 = 4t^2c^2 = 4*c*(t^2 c)`; `nlinarith`/`ring_nf`.
- Band, for `r` with `1 < r < R`:
  * lower `k ≤ f A B C r`:  `f(r) - 4*t*c = c*r + 2*t*c + t^2*c/r - 4*t*c = c*(r-t)^2/r ≥ 0`
    (factor; `c ≥ 0`, `r > 0`).  So `f(r) ≥ 4*t*c`.  And `4*t*c > 4*t*(k/(4*t)) = k`
    (from `c > k/(4t)`, `t > 0`).  Hence `k ≤ f(r)`.
  * upper `f A B C r < k+1`:  with `R = t^2`, `f(r) - (1+t)^2*c = c*(r-1)*(r-t^2)/r`
    (factor: `r + t^2/r - 1 - t^2 = (r-1)(r-t^2)/r`).  For `1 < r < R = t^2`:
    `r-1 > 0`, `r - t^2 < 0`, `r > 0`, `c > 0` ⟹ `f(r) < (1+t)^2*c`.  And
    `(1+t)^2*c < k+1` (from `c < (k+1)/(1+t)^2`).  Hence `f(r) < k+1`.

All of the "factor" steps are `field_simp [ne_of_gt (show (0:ℝ) < r ...)]; ring` identities;
the sign conclusions are `nlinarith`/`positivity` with `sq_nonneg (r - t)`, `mul_pos`, etc.

---

## Pieces D (assembler, done separately): `integer_floor_le_32`, `floor_32_realized`

`integer_floor_le_32`: apply `spectrum_upper` at `R = 2` to get `(k:ℝ) ≤ K 2`, combine with
`K_two_mem.2` (`K 2 < 33`) to get `(k:ℝ) < 33`, hence the integer `k ≤ 32` (`Int.lt_iff_add_one_le`
/ `by exact_mod_cast`).  `floor_32_realized`: `spectrum_realize 2 32` needs `32 < K 2`, which is
`K_two_mem.1`.
