/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Convert
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Square-root peaks in Van Eck's sequence

The unboundedness and infinitely-many-zeros theorem is by Jan Ritsema van Eck,
published as Theorem 8.2 in N. J. A. Sloane,
"The On-Line Encyclopedia of Integer Sequences" (2013).
Jordan Linus gave the earlier square-root lower bound with coefficient 1 (OEIS, 2019).
The two-envelope bound and formalizations here are by @DomTheDeveloper. The zero-indexed state and its
transition below reproduce the Formal Conjectures definitions contributed by
@derekste at commit 9097e2f90e66, FormalConjectures/OEIS/181391.lean.
-/

namespace OeisA181391

/-- The state used to generate Van Eck's sequence at a given index. The map `lastSeen` records
the most recent occurrence strictly before the current index. -/
structure State where
  current : ℕ
  lastSeen : ℕ → Option ℕ

/-- Advance the sequence from index `n`, recording the old current value only after computing the
next value. -/
def step (n : ℕ) (s : State) : State :=
  { current := match s.lastSeen s.current with
      | some j => n - j
      | none => 0
    lastSeen := Function.update s.lastSeen s.current (some n) }

/-- The state of Van Eck's sequence at index `n`. -/
def state : ℕ → State
  | 0 => ⟨0, fun _ ↦ none⟩
  | n + 1 => step n (state n)

/-- Van Eck's sequence, indexed from zero. -/
def a (n : ℕ) : ℕ :=
  (state n).current

private theorem transition (n : ℕ) : a (n + 1) =
    match (state n).lastSeen (a n) with
    | some j => n - j
    | none => 0 := rfl

private theorem seen (n x j : ℕ) : (state n).lastSeen x = some j ↔
    j < n ∧ a j = x ∧ ∀ k, j < k → k < n → a k ≠ x := by
  induction n with
  | zero => simp [state]
  | succ n ih =>
    change Function.update (state n).lastSeen (a n) (some n) x = some j ↔ _
    by_cases h : x = a n
    · subst x
      rw [Function.update_self]
      constructor
      · intro e
        obtain rfl : n = j := Option.some.inj e
        exact ⟨by omega, rfl, by omega⟩
      · rintro ⟨hj, _, hk⟩
        by_contra ne
        have nj : n ≠ j := fun eq => ne (congrArg some eq)
        have : j < n := by omega
        exact hk n this (by omega) rfl
    · rw [Function.update_of_ne h, ih]
      constructor
      · rintro ⟨hj, eq, hk⟩
        refine ⟨by omega, eq, fun k h₁ h₂ => ?_⟩
        rcases Nat.lt_or_eq_of_le (by omega : k ≤ n) with lt | rfl
        · exact hk k h₁ lt
        · exact Ne.symm h
      · rintro ⟨hj, eq, hk⟩
        refine ⟨?_, eq, fun k h₁ h₂ => hk k h₁ (by omega)⟩
        by_contra! bad
        obtain rfl : j = n := by omega
        exact h eq.symm

private theorem follow_back {n : ℕ} (h : 0 < a (n+1)) :
    a (n - a (n+1)) = a n := by
  cases e : (state n).lastSeen (a n) with
  | none => simp [transition n, e] at h
  | some j =>
    obtain ⟨lt, eq, _⟩ := (seen ..).1 e
    rw [transition n, e]
    simpa [show n - (n-j) = j by omega] using eq

private theorem next_return {i : ℕ} (later : ∃ j, i < j ∧ a j = a i) :
    ∃ k, 0 < k ∧ a (i+k) = a i ∧ a (i+k+1) = k := by
  classical
  let j := Nat.find later
  obtain ⟨lt, eq⟩ := Nat.find_spec later
  have no : ∀ k, i < k → k < j → a k ≠ a i := by
    intro k hik hkj hek
    exact (Nat.find_min later hkj) ⟨hik, hek⟩
  have e := (seen j (a i) i).2 ⟨lt, rfl, no⟩
  refine ⟨j-i, by omega, ?_, ?_⟩ <;> rw [show i+(j-i)=j by omega]
  · exact eq
  · rw [transition, eq, e]

/-- A bounded sequence has only finitely many final occurrences of symbols. -/
private theorem bounded_last {f : ℕ → ℕ} {M : ℕ} (bound : ∀ i, f i ≤ M) :
    ∃ T : ℕ, ∀ i, T < i → ∃ j, i < j ∧ f j = f i := by
  let s : Set ℕ := {i | ¬ ∃ j, i < j ∧ f j = f i}
  have inj : Set.InjOn f s := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with lt | same | gt
    · exact False.elim (hi ⟨j, lt, eq.symm⟩)
    · exact same
    · exact False.elim (hj ⟨i, gt, eq⟩)
  have hf : (f '' s).Finite := (Set.finite_Iic M).subset (by
    rintro _ ⟨i, _, rfl⟩; exact bound i)
  obtain ⟨T, hT⟩ := (hf.of_finite_image inj).bddAbove
  refine ⟨T, fun i hi => ?_⟩
  by_contra hn
  exact (Nat.not_le_of_lt hi) (hT (show i ∈ s from hn))

theorem unbounded (M : ℕ) : ∃ n, M < a n := by
  classical
  by_contra! bound
  obtain ⟨T, hT⟩ := bounded_last bound
  let W (i : ℕ) (j : Fin (M+2)) : Fin (M+1) := ⟨a (i+j.val), by have := bound (i+j.val); omega⟩
  -- Space the sampled blocks so the later position stays past T during the rewind.
  let sample (r : ℕ) := W ((T+1)*r)
  obtain ⟨r,s,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite sample
  have ordered : ∃ r s, r < s ∧ sample r = sample s := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact ⟨r,s,lt,eq⟩
    · exact ⟨s,r,gt,eq.symm⟩
  obtain ⟨r,s,lt,eq⟩ := ordered
  let d := (T+1)*(s-r)
  have hd : T < d := by
    have := Nat.mul_le_mul_left (T+1) (by omega : 1 ≤ s-r)
    dsimp [d]; omega
  have add : (T+1)*r+d = (T+1)*s := by
    dsimp [d]; rw [← Nat.mul_add]; congr 1; omega
  let agree (i : ℕ) := ∀ k : ℕ, k < M+2 → a (i+k) = a (i+d+k)
  have start : agree ((T+1)*r) := by
    intro k hk
    have e := congrArg Fin.val (congrFun eq ⟨k,hk⟩)
    simpa [sample,W,add] using e
  have rewind (i : ℕ) (h : agree (i+1)) : agree i := by
    intro k hk
    cases k with
    | succ k => simpa [Nat.add_assoc, Nat.add_comm 1, Nat.add_left_comm] using h k (by omega)
    | zero =>
      obtain ⟨g,pos,ret,gap⟩ := next_return (hT (i+d) (by omega))
      have hg : g ≤ M := gap ▸ bound (i+d+g+1)
      have offset (k : ℕ) (hp : 0 < k) (lim : k ≤ M+1) : a (i+k) = a (i+d+k) := by
        have e := h (k-1) (by omega)
        convert e using 1 <;> congr 1 <;> omega
      have gg : a (i+g+1) = g := by
        rw [Nat.add_assoc, offset (g+1) (by omega) (by omega), ← Nat.add_assoc, gap]
      have back := follow_back (n:=i+g) (by omega)
      rw [gg, show i+g-g=i by omega] at back
      simpa using back.trans ((offset g pos (by omega)).trans ret)
  have rewind_many (k i : ℕ) (h : agree (i+k)) : agree i := by
    induction k generalizing i with
    | zero => simpa using h
    | succ k ih => exact rewind i (ih (i+1) (by convert h using 1; omega))
  have root := rewind_many ((T+1)*r) 0 (by simpa using start)
  have zd : a d = 0 := by simpa [show a 0 = 0 by rfl] using (root 0 (by omega)).symm
  have zd1 : a (d+1) = 0 := by simpa [show a 1 = 0 by rfl] using (root 1 (by omega)).symm
  have past : ∃ j, j < d ∧ a j = a d := ⟨0, by omega, by rw [zd]; rfl⟩
  let j := Nat.findGreatest (fun j => a j = a d) (d-1)
  obtain ⟨v,hv,eqv⟩ := past
  have ej : a j = a d := Nat.findGreatest_spec (P:=fun j => a j = a d) (by omega : v ≤ d-1) eqv
  have lj : j < d := by have := Nat.findGreatest_le (P:=fun j => a j = a d) (n:=d-1); omega
  have last : ∀ k, j < k → k < d → a k ≠ a d := by
    intro k h₁ h₂ e
    have := Nat.le_findGreatest (P:=fun j => a j = a d) (by omega : k ≤ d-1) e
    omega
  have e := (seen d (a d) j).2 ⟨lj,ej,last⟩
  rw [transition, e] at zd1
  have zero_gap : d - j = 0 := zd1
  omega

/-- A first occurrence above the whole initial segment forces a later zero. -/
theorem arbitrarily_late_zero (L : ℕ) : ∃ n, L < n ∧ a n = 0 := by
  classical
  let M := (Finset.range (L+1)).sup a
  have ex := unbounded M
  let j := Nat.find ex
  have hj : M < a j := Nat.find_spec ex
  have late : L < j := by
    by_contra! small
    have h : j ∈ Finset.range (L+1) := Finset.mem_range.mpr (by omega)
    exact (not_le_of_gt hj) (Finset.le_sup h)
  refine ⟨j+1, by omega, ?_⟩
  rw [transition]
  cases e : (state j).lastSeen (a j) with
  | none => rfl
  | some k =>
    obtain ⟨lt,eq,_⟩ := (seen ..).1 e
    exact False.elim ((Nat.find_min ex lt) (eq ▸ hj))

private theorem first_before_zero {i j : ℕ} (hi : i < j) (hz : a (j+1) = 0) :
    a i ≠ a j := by
  classical
  intro eq
  let k := Nat.findGreatest (fun v => a v = a j) (j-1)
  have ek : a k = a j := Nat.findGreatest_spec (P:=fun v => a v = a j) (by omega : i ≤ j-1) eq
  have lk : k < j := by have := Nat.findGreatest_le (P:=fun v => a v = a j) (j-1); omega
  have e := (seen j (a j) k).2 ⟨lk,ek,by
    intro v h₁ h₂ eqv
    have := Nat.le_findGreatest (P:=fun v => a v = a j) (by omega : v ≤ j-1) eqv
    omega⟩
  rw [transition,e] at hz
  have : j-k = 0 := hz
  omega

private theorem later_return_exists {z : ℕ} (h : a z = 0) :
    ∃ k, 0 < k ∧ a (z+k) = 0 ∧ a (z+k+1) = k := by
  obtain ⟨j,hj,ej⟩ := arbitrarily_late_zero z
  simpa [h] using next_return (i:=z) ⟨j,hj,ej.trans h.symm⟩

private noncomputable def zeroStep (z : {i : ℕ // a i = 0}) : {i : ℕ // a i = 0} :=
  ⟨z.val + Nat.find (later_return_exists z.property), (Nat.find_spec (later_return_exists z.property)).2.1⟩

private theorem zeroStep_spec (z : {i : ℕ // a i = 0}) :
    z.val < (zeroStep z).val ∧ a ((zeroStep z).val + 1) = (zeroStep z).val - z.val := by
  obtain ⟨pos,_,e⟩ := Nat.find_spec (later_return_exists z.property)
  change z.val < z.val + _ ∧ a (z.val + _ + 1) = z.val + _ - z.val
  exact ⟨by omega,by simpa using e⟩

/-- Two eventual square-root envelopes, for all terms and for terms immediately
after a zero, respectively, must have coefficient product at least two. -/
theorem square_root_peaks (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (hAB : A*B < 2) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧
      (A * Real.sqrt n < a n ∨ (a (n-1) = 0 ∧ B * Real.sqrt n < a n)) := by
  classical
  by_contra! h
  obtain ⟨E,lo,high⟩ := exists_between (show B/2 < 1/A by
    apply (lt_div_iff₀ hA).2; nlinarith)
  have hE : 0 < E := by linarith
  have prod : A*E < 1 := by have := (lt_div_iff₀ hA).1 high; linarith
  obtain ⟨K,hK⟩ := exists_nat_gt ((B^2/(2*E-B))^2)
  obtain ⟨w,hw,zw⟩ := arbitrarily_late_zero (N+K+1)
  let walk : ℕ → {i : ℕ // a i = 0} := Nat.rec ⟨w,zw⟩ (fun _ z => zeroStep z)
  let z (k : ℕ) := (walk k).val
  have step (k : ℕ) : z k < z (k+1) ∧ a (z (k+1)+1) = z (k+1) - z k := zeroStep_spec (walk k)
  have mono : StrictMono z := strictMono_nat_of_lt_succ (fun k => (step k).1)
  have start (k : ℕ) : w ≤ z k := mono.monotone (Nat.zero_le k)
  let x (k : ℕ) := Real.sqrt (z k + 1 : ℕ)
  have sq (k : ℕ) : x k ^ 2 = (z k : ℝ) + 1 := by
    dsimp [x]; rw [Real.sq_sqrt (by positivity)]; push_cast; rfl
  have inc (k : ℕ) : x (k+1) ≤ x k + E := by
    have hs := step k
    have ht := h (z (k+1)+1) (by have := start (k+1); omega)
    have bound := ht.2 (by simpa using (walk (k+1)).property)
    rw [hs.2, Nat.cast_sub hs.1.le] at bound
    change (z (k+1) : ℝ) - z k ≤ B * x (k+1) at bound
    have y0 : 0 < x (k+1) := Real.sqrt_pos.2 (by positivity)
    have x0 : 0 ≤ x k := Real.sqrt_nonneg _
    have xy : x k ≤ x (k+1) := Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_succ hs.1.le)
    have gap : x (k+1) - x k ≤ B := by
      by_contra! bad
      nlinarith [sq k, sq (k+1), mul_pos (sub_pos.mpr bad) y0, mul_nonneg x0 (sub_nonneg.mpr xy)]
    have large : B^2/(2*E-B) ≤ x (k+1) := by
      have hk : (K : ℝ) ≤ z (k+1) := by exact_mod_cast (show K ≤ z (k+1) by have := start (k+1); omega)
      nlinarith [sq (k+1), sq_nonneg (B^2/(2*E-B) - x (k+1))]
    have threshold := (div_le_iff₀ (show 0 < 2*E-B by linarith)).1 large
    by_contra! bad
    nlinarith [sq k, sq (k+1), mul_pos y0 (show 0 < x (k+1)-x k-E by linarith),
      mul_nonneg (show 0 ≤ B-(x (k+1)-x k) by linarith) (show 0 ≤ B+(x (k+1)-x k) by linarith)]
  have upper (k : ℕ) : x k ≤ x 0 + k * E := by
    induction k with
    | zero => simp
    | succ k ih => push_cast; linarith [inc k]
  let v (i : ℕ) := a (z i-1)
  have inj : Function.Injective v := by
    have ne (i j : ℕ) (lt : i < j) : v i ≠ v j := by
      have := start i
      have := mono lt
      exact first_before_zero (by omega : z i - 1 < z j - 1)
        (by rw [show z j-1+1 = z j by omega]; exact (walk j).property)
    intro i j e
    rcases lt_trichotomy i j with lt | same | gt
    · exact False.elim (ne i j lt e)
    · exact same
    · exact False.elim (ne j i gt e.symm)
  have lower (k : ℕ) : (k : ℝ) ≤ A * x k := by
    obtain ⟨i,hi,big⟩ : ∃ i ≤ k, k ≤ v i := by
      by_contra! small
      let f (i : Fin (k+1)) : Fin k := ⟨v i,small i (by omega)⟩
      have hf : Function.Injective f := fun _ _ e => Fin.ext (inj (congrArg Fin.val e))
      have := Fintype.card_le_of_injective f hf
      simp at this
    have pos := start i
    have b := (h (z i-1) (by omega)).1
    have s : Real.sqrt (z i-1 : ℕ) ≤ x k :=
      Real.sqrt_le_sqrt (by exact_mod_cast (show z i-1 ≤ z k+1 by have := mono.monotone hi; omega))
    exact (by exact_mod_cast big : (k : ℝ) ≤ v i).trans (b.trans (mul_le_mul_of_nonneg_left s hA.le))
  obtain ⟨k,hk⟩ := exists_nat_gt (A*x 0/(1-A*E))
  have := (div_lt_iff₀ (show 0 < 1-A*E by linarith)).1 hk
  nlinarith [lower k, mul_le_mul_of_nonneg_left (upper k) hA.le]

/-- Every positive coefficient below √2 is exceeded at arbitrarily late indices. -/
theorem sqrt_two_lower_bound (c : ℝ) (hc : 0 < c) (hc2 : c < Real.sqrt 2) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ c * Real.sqrt n < a n := by
  have h2 : c*c < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      mul_pos (sub_pos.mpr hc2) (show 0 < Real.sqrt 2 + c by positivity)]
  obtain ⟨n, hn, h | ⟨_, h⟩⟩ := square_root_peaks c c hc hc h2 N <;> exact ⟨n,hn,h⟩

#print axioms sqrt_two_lower_bound
#print axioms unbounded
#print axioms arbitrarily_late_zero
#print axioms square_root_peaks

end OeisA181391
