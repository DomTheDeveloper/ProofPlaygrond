import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Finset
namespace Budget.Cover

/-- Layer-cake expansion for a truncated prime-power valuation. -/
def layers (p v : ℕ) : ℕ → ℕ
  | 0 => 1
  | h+1 => layers p v h + if h<v then (p-1)*p^h else 0

theorem layers_eq {p : ℕ} (hp : 0<p) (v h : ℕ) : layers p v h=p^(min v h) := by
  induction h with
  | zero => simp [layers]
  | succ h ih =>
    rw [layers,ih]
    by_cases hv : h<v
    · rw [if_pos hv,min_eq_right (by omega : h≤v),min_eq_right (by omega : h+1≤v),pow_succ]
      have e : 1+(p-1)=p := by omega
      calc p^h+(p-1)*p^h = p^h*(1+(p-1)) := by ring
           _ = p^h*p := by rw [e]
    · rw [if_neg hv,min_eq_left (by omega : v≤h),min_eq_left (by omega : v≤h+1),add_zero]

/-- If exactly two simple roots survive at each level, the mean value of the gcd
is 1+2h. The tail hypothesis is the normalized exact count of those lifts. -/
theorem local_moment {R : Type*} [Fintype R] (p : ℕ) (hp : 0<p) (w : R→ℕ) (h : ℕ)
    (tail : ∀k<h, (univ.filter (fun x => k<w x)).card*((p-1)*p^k)=2*Fintype.card R) :
    ∑ x:R, p^(min (w x) h) = Fintype.card R*(1+2*h) := by
  have go (j : ℕ) (le : j≤h) : ∑ x:R, layers p (w x) j = Fintype.card R*(1+2*j) := by
    induction j with
    | zero => simp [layers]
    | succ j ih =>
      simp only [layers,sum_add_distrib]
      rw [ih (by omega : j≤h)]
      have e : (∑ x:R, if j<w x then (p-1)*p^j else 0) =
          (univ.filter (fun x => j<w x)).card*((p-1)*p^j) := by
        rw [← Finset.sum_filter]
        simp
      rw [e,tail j (by omega)]
      ring
  simpa [layers_eq hp] using go h (le_refl h)

/-- The independent local means multiply over the Cartesian product of residues. -/
theorem independent_mass {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀i,Fintype (R i)]
    (w : (i:ι)→R i→ℕ) (c : ι→ℕ) (means : ∀i, ∑ x:R i, w i x= Fintype.card (R i)*c i) :
    ∑ x:(i:ι)→R i, ∏ i, w i (x i) = (∏ i,Fintype.card (R i))*(∏ i,c i) := by
  classical
  rw [←Fintype.prod_sum]
  simp only [means,Finset.prod_mul_distrib]

/-- Any list covering every residue at threshold A must have at least A/C entries
when each portfolio has mean at most C. No independence between portfolios is assumed. -/
theorem cover_bound {R I : Type*} [Fintype R] [Nonempty R] [Fintype I]
    (score : I→R→ℕ) (A C : ℕ)
    (mass : ∀ i,∑ x:R,score i x≤Fintype.card R*C)
    (covers : ∀ x, ∃i,A≤score i x) :
    A≤Fintype.card I*C := by
  classical
  have point (x : R) : A≤∑ i:I,score i x := by
    obtain ⟨i,hi⟩ := covers x
    exact hi.trans (Finset.single_le_sum (f:=fun k => score k x) (fun _ _ => Nat.zero_le _) (mem_univ i))
  have total : ∑ x:R, A ≤ ∑ i:I, Fintype.card R*C := (Finset.sum_le_sum (fun x _ => point x)).trans
    ((Finset.sum_comm (f:=fun x i => score i x)).le.trans (Finset.sum_le_sum (fun i _ => mass i)))
  have total' : Fintype.card R*A ≤ Fintype.card R*(Fintype.card I*C) := by
    simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using total
  exact Nat.le_of_mul_le_mul_left total' Fintype.card_pos

end Budget.Cover
