import FactoringLean.Grouping
import FactoringLean.Rates

namespace FactoringLean.Grouping
open Finset Factoring.Aux

/-- The new selector meets the exact original grouping predicate on the encoded assignment. -/
theorem selected_ok {R : Type*} [CommRing R] {g K : ℕ} (N : Net R g)
    (P U : ℕ) (hfit : N.Fits P) (htot : N.total ≤ U) (hK : 2≤K) (hg : g=3*K^8) :
    okG N K ((K*U+g*P)/K^3) (by omega)
      (finFunctionFinEquiv (select N.cc P hK)) := by
  let f := select N.cc P hK
  obtain ⟨hs,hl⟩ := select_good hK N.cc N.cc_self N.cc_symm P hfit hg
  constructor
  · intro γ
    rw [chiOf_code]
    have h := hs γ
    simp only [grpSize,Finset.sum_boole] at h
    exact_mod_cast h
  · intro γ δ hlt
    rw [chiOf_code]
    have h := hl γ δ hlt.ne
    rw [← Net.coarsen_c_eq _ _ hlt.ne,N.totU_cc] at h
    have hn : K^3*(N.coarsen f).c γ δ ≤ K*N.total+g*P := by exact_mod_cast h
    apply (Nat.le_div_iff_mul_le (by positivity)).2
    rw [Nat.mul_comm]
    exact hn.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ htot) _)

/-- Substitution preserves the network's exact contraction value. -/
theorem selected_value {R : Type*} [CommRing R] {g K : ℕ} (N : Net R g)
    (P U : ℕ) (hfit : N.Fits P) (htot : N.total ≤ U) (hK : 2≤K) (hg : g=3*K^8) :
    ((N.coarsen (select N.cc P hK)).toClique ((K*U+g*P)/K^3)).value = N.value := by
  have h := okG_value (K := K) N (by omega) (selected_ok N P U hfit htot hK hg)
  simpa only [chiOf_code] using h

/-- A coarse operation budget counts unary-weight lookups, excluding integer and data-structure
costs. Each of g rounds scores at most 2K choices. Each term evaluates at most gK weights. -/
def lookupBudget (g K : ℕ) : ℕ := 2*g*K * Fintype.card (Index g K) * (g*K)

theorem lookup_budget_bound {K : ℕ} (hK : 1≤K) :
    lookupBudget (3*K^8) K ≤ 2088*K^52 := by
  have hp (j : ℕ) : 1 ≤ K^j := Nat.one_le_pow _ _ hK
  have hsize : 3*K^8+1 ≤ 4*K^8 := by have := hp 8; omega
  have hload : (3*K^8)^2+1 ≤ 10*K^16 := by nlinarith only [hp 16]
  have h17 : K^17 ≤ K^34 := Nat.pow_le_pow_right hK (by decide)
  have hcount : Fintype.card (Index (3*K^8) K) ≤ 116*K^34 := by
    rw [term_count]
    nlinarith only [Nat.mul_le_mul_left K (Nat.pow_le_pow_left hsize 2),
      Nat.mul_le_mul_left (K^2) (Nat.pow_le_pow_left hload 2),h17]
  unfold lookupBudget
  calc _ ≤ 2*(3*K^8)*K*(116*K^34)*(3*K^8*K) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcount)
    _ = _ := by ring

end FactoringLean.Grouping

namespace FactoringLean.Engine
open Factoring.Aux

/-- When a grouping level is active, its group count has K^40 ≤ n. -/
theorem active_lookup_budget {n : ℕ} (h : 0<ellOf n) :
    let K := Kb K0u (ellOf n)
    (Grouping.lookupBudget (3*K^8) K)^10 ≤ 2088^10*n^13 := by
  let K := Kb K0u (ellOf n)
  have hk : 1≤K := by have := Kb48_ge48 (ellOf n); dsimp [K]; omega
  have hb : K^40 ≤ n := Kb_ellOf_le h
  calc (Grouping.lookupBudget (3*K^8) K)^10 ≤ (2088*K^52)^10 :=
        Nat.pow_le_pow_left (Grouping.lookup_budget_bound hk) _
    _ = 2088^10*(K^40)^13 := by rw [mul_pow,←pow_mul,←pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 13)

private theorem groups_grow (d : ℕ) : 2^(16^d) ≤ Kb K0u d := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [pow_succ,pow_mul,Kb_succ]
    have h := Nat.pow_le_pow_left ih 16
    omega

/-- The homogeneous 23/24 term can shrink by at most this factor on the published schedule. -/
theorem decay_at_scheduled_depth {n : ℕ} (hn : 2≤n) :
    24^(64*ellOf n) ≤ 23^(64*ellOf n)*Nat.log 2 n := by
  let l := ellOf n
  have hdepth : 16^l ≤ Nat.log 2 n := by
    by_cases h : l=0
    · simpa [h] using Nat.le_log_of_pow_le (by decide : 1<2) (show 2^1 ≤ n by omega)
    · have hk : Kb K0u l ^40 ≤ n := Kb_ellOf_le (by change 1≤l; omega)
      exact Nat.le_log_of_pow_le (by decide) ((groups_grow _).trans
        ((Nat.le_self_pow (by decide : 40≠0) _).trans hk))
  have hbase : 24^64 ≤ 23^64 * 16 := by decide
  have hh := Nat.pow_le_pow_left hbase l
  rw [mul_pow,← pow_mul,← pow_mul] at hh
  exact hh.trans (Nat.mul_le_mul_left _ hdepth)

/-- Any W budgeting the homogeneous width term satisfies W^64 log₂(n) ≥ n^64.
This bounds the geometric estimate alone, not the actual network width. -/
theorem nominal_width_floor {n W : ℕ} (hn : 2≤n)
    (h : n*23^(ellOf n) ≤ W*24^(ellOf n)) :
    n^64 ≤ W^64*Nat.log 2 n := by
  have hs := Nat.pow_le_pow_left h 64
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul,Nat.mul_comm (ellOf n) 64] at hs
  have hu := Nat.mul_le_mul_left (W^64) (decay_at_scheduled_depth hn)
  have hx : 23^(64*ellOf n)*n^64 ≤ 23^(64*ellOf n)*(W^64*Nat.log 2 n) := by
    calc _ = n^64*23^(64*ellOf n) := Nat.mul_comm .. 
         _ ≤ W^64*24^(64*ellOf n) := hs
         _ ≤ _ := by simpa only [mul_comm, mul_left_comm, mul_assoc] using hu
  exact Nat.le_of_mul_le_mul_left hx (by positivity)

end FactoringLean.Engine
