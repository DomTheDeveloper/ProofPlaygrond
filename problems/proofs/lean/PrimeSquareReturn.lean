import ProperFactorPredecessors

/-! # An excluded residue class for two proper-factor steps
The iterations are due to Kevin L. Schwartz and Christian N. K. Anderson.
Proof and formalization by Dom the Developer.
-/
namespace A362684.ReturnCover
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private def q (k : Fin 11) : ℕ := #[3, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321][k.val]!
-- Bit j records whether j is a square plus eight modulo the given modulus.
private def mask (k : Fin 11) : ℕ := #[5, 28, 46, 839, 7088, 491239204, 1660894525401, 1433996303543712696, 334661689468290555564915061311301234195380006, 2089143794394604081708814652921270252937543963914302069362615430125813503596634349003812818624082787, 43509928587369860097343365385576571021823188092737525567233538541480102171328346048756209453250943124100058091242181076999782250974022505846615308687269618377980597609079096477236223148110468725681299574334263984744609623679605203425636358009323135407830836196198285589510493480762251990843135658962217148347036909038658408942550900073725433612504856718226448155180315260172327313262743747118989309][k.val]!
private def primeBase (u : ℕ) := 7678439 + 4*u
private def discriminant (s u p : ℕ) := (4*s+1)^2+4*u*p

private theorem facts : ∀ k : Fin 11, 1 < q k ∧ q k ≤ 1321 ∧
    2^60 % q k = 1 ∧ (2^60-1) % q k = 0 := by decide
private theorem sound : ∀ k : Fin 11, ∀ r : Fin (q k),
    (mask k).testBit ((r.val^2+8) % q k) = true := by decide
private theorem cover : ∀ i j : Fin 60, ∃ k : Fin 11,
    primeBase (2^j.val) % q k = 0 ∨
    (mask k).testBit (discriminant (2^i.val) (2^j.val) (primeBase (2^j.val)) % q k) = false := by decide

private theorem period (k : Fin 11) (a : ℕ) : 2^a ≡ 2^(a%60) [MOD q k] := by
  have H : 2^60 ≡ 1 [MOD q k] := by
    change _ % _ = 1 % _
    rw [(facts k).2.2.1, Nat.mod_eq_of_lt (facts k).1]
  calc
    2^a = (2^60)^(a/60)*2^(a%60) := by rw [← pow_mul,← pow_add]; congr 1; omega
    _ ≡ 1^(a/60)*2^(a%60) [MOD q k] := (H.pow _).mul_right _
    _ = _ := by simp

private theorem obstruction (a b l p z : ℕ) (hp : p.Prime)
    (h : p = primeBase (2^b)+(2^60-1)*l)
    (hz : z^2+8=discriminant (2^a) (2^b) p) : False := by
  obtain ⟨k, hk⟩ := cover ⟨a%60,Nat.mod_lt _ (by decide)⟩ ⟨b%60,Nat.mod_lt _ (by decide)⟩
  have zero : 2^60-1 ≡ 0 [MOD q k] := (facts k).2.2.2
  have pp : p ≡ primeBase (2^(b%60)) [MOD q k] := by
    rw [h]; unfold primeBase
    simpa using (((period k b).mul_left 4).add_left 7678439).add (zero.mul_right l)
  rcases hk with hk|hk
  · have dv : q k ∣ p := Nat.dvd_of_mod_eq_zero (Eq.trans pp hk)
    rcases (Nat.dvd_prime hp).mp dv with h1 | h1
    · have := (facts k).1; omega
    · have := (facts k).2.1; unfold primeBase at h; omega
  · have eq := (((period k a).mul_left 4).add_right 1).pow 2
    have diff := eq.add (((period k b).mul_left 4).mul pp)
    change discriminant (2^a) (2^b) p ≡ _ [MOD q k] at diff
    rw [← hz] at diff
    have red : z % q k ≡ z [MOD q k] := Nat.mod_modEq _ _
    have rr := ((red.pow 2).add_right 8).trans diff
    have hh := sound k ⟨z%q k,Nat.mod_lt _ (by have := (facts k).1; omega)⟩
    change _ = _ at rr
    change (mask k).testBit (((z%q k)^2+8)%q k) = true at hh
    rw [rr] at hh
    exact Bool.noConfusion (hh.symm.trans hk)

private theorem active_formula (a p e y : ℕ) (hp : p.Prime) (hn : p ≠ 2)
    (hy : 2 < y) (hit : step (2^a*p^e) = y) :
    (y:ℤ) = 2+((p:ℤ)-4*(2:ℤ)^a)*↑(∑ i ∈ Finset.range e,p^i) := by
  have nz : 2^a*p^e ≠ 0 := mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ hp.ne_zero)
  simp only [step,nz,↓reduceIte] at hit
  have H := prime_power_identity a p e hp hn
  dsimp only at H
  have eq : 4*((2^a*p^e:ℕ):ℤ)+1-↑((2*(2^a*p^e)).divisors.sum id)=(y:ℤ) := by omega
  rwa [eq] at H

/-- No square-prime to single-prime dyadic chain ends in this progression. -/
theorem no_return (a b r p l : ℕ) (hr : r.Prime) (hp : p.Prime)
    (hr2 : r ≠ 2) (hp2 : p ≠ 2)
    (first : step (2^a*r^2) = 2^b*p) :
    step (2^b*p) ≠ 7678441+(2^60-1)*l := by
  intro last
  let T := 7678441+(2^60-1)*l
  have ht : 2 < T := by dsimp [T]; omega
  have g := active_formula b p 1 T hp hp2 ht (by simpa [T] using last)
  simp only [Finset.sum_range_one,pow_zero,Nat.cast_one,mul_one] at g
  have pp : p = primeBase (2^b)+(2^60-1)*l := by
    unfold primeBase; dsimp [T] at g
    zify
    push_cast at *
    linarith
  have hy : 2 < 2^b*p := by
    have h1 : 0 < 2^b := by positivity
    have h2 : 2 < p := by unfold primeBase at pp; omega
    exact h2.trans_le (Nat.le_mul_of_pos_left _ h1)
  have f := active_formula a r 2 _ hr hr2 hy first
  simp [Finset.sum_range_succ] at f
  let d : ℤ := 2*(r:ℤ)+1-4*2^a
  apply obstruction a b l p d.natAbs hp pp
  unfold discriminant
  zify
  rw [sq_abs]
  dsimp [d]
  linear_combination -4*f
#print axioms no_return
end A362684.ReturnCover
