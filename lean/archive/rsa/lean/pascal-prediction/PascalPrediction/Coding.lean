import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.OfFn
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Binary character rows, polynomial collisions and the public-word menu bound. -/
namespace PascalPrediction.Coding
open scoped BigOperators
open Polynomial

/-- Count the masks for which the two signed characters agree. The list records
which coordinate coefficients differ. Each recursive branch fixes one mask bit. -/
def maskHits : List Bool → Bool → ℕ
  | [], false => 1
  | [], true => 0
  | b :: bs, s => maskHits bs s + maskHits bs (if b then !s else s)

theorem complementary (bs : List Bool) :
    maskHits bs false + maskHits bs true = 2^bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp [maskHits, pow_succ] <;> omega

theorem half_of_different (bs : List Bool) (h : true ∈ bs) (s : Bool) :
    2 * maskHits bs s = 2^bs.length := by
  induction bs generalizing s with
  | nil => simp at h
  | cons b bs ih =>
    cases b with
    | false =>
      have h' : true ∈ bs := by simpa using h
      have h'' := ih h' s
      simp [maskHits, pow_succ]
      omega
    | true =>
      have h' := complementary bs
      cases s <;> simp [maskHits, pow_succ] <;> omega

theorem maskHits_le (bs : List Bool) (s : Bool) : maskHits bs s ≤ 2^bs.length := by
  have h := complementary bs
  cases s <;> omega

section Field
variable {F : Type*} [Field F] [DecidableEq F]

def equalRows (rows : Finset F) (p r : F[X]) : Finset F :=
  rows.filter (fun x ↦ p.eval x = r.eval x)

theorem collision_card (rows : Finset F) {p r : F[X]} {d : ℕ}
    (hne : p ≠ r) (hp : p.natDegree ≤ d) (hr : r.natDegree ≤ d) :
    (equalRows rows p r).card ≤ d := by
  have hdeg : (p-r).natDegree ≤ d := (Polynomial.natDegree_sub_le p r).trans (max_le hp hr)
  refine le_trans ?_ hdeg
  apply Polynomial.card_le_degree_of_subset_roots
  intro x hx
  have he : p.eval x = r.eval x := (Finset.mem_filter.mp hx).2
  apply (Polynomial.mem_roots (sub_ne_zero.mpr hne)).mpr
  simp [Polynomial.IsRoot, he]

theorem menu_collision_card (rows : Finset F) (menu : Finset F[X]) (p : F[X]) (d : ℕ)
    (hp : p.natDegree ≤ d) (hm : ∀ r ∈ menu, p ≠ r ∧ r.natDegree ≤ d) :
    (menu.biUnion (equalRows rows p)).card ≤ menu.card*d := by
  classical
  calc
    _ ≤ ∑ r ∈ menu, (equalRows rows p r).card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ menu, d := Finset.sum_le_sum (fun r hr ↦
      collision_card rows (hm r hr).1 hp (hm r hr).2)
    _ = _ := by simp

/-- Total hits for an arbitrary choice of a menu polynomial and row sign at each
row. The two row-budget hypotheses are discharged by parity cancellation and
the trivial row size, respectively. Additional E changed bits increase hits by at most E. -/
theorem stitched_budget (rows : Finset F) (menu : Finset F[X]) (p : F[X])
    (d Q : ℕ) (hits : F → ℕ) (hp : p.natDegree ≤ d)
    (hm : ∀ r ∈ menu, p ≠ r ∧ r.natDegree ≤ d)
    (hall : ∀ x ∈ rows, hits x ≤ Q)
    (hoff : ∀ x ∈ rows, x ∉ menu.biUnion (equalRows rows p) → 2 * hits x ≤ Q) :
    2 * (∑ x ∈ rows, hits x) ≤ Q * (rows.card + menu.card*d) := by
  classical
  let E := menu.biUnion (equalRows rows p)
  have hE : E.card ≤ menu.card*d := menu_collision_card rows menu p d hp hm
  have hsub : E ⊆ rows := by
    intro x hx
    obtain ⟨r, _, hxr⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hxr).1
  have hfilter : rows.filter (fun x ↦ x ∈ E) = E := by
    ext x
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hx ↦ hsub hx
  calc
    2 * (∑ x ∈ rows, hits x) = ∑ x ∈ rows, 2*hits x := Finset.mul_sum ..
    _ ≤ ∑ x ∈ rows, (Q + if x ∈ E then Q else 0) := by
      apply Finset.sum_le_sum
      intro x hx
      by_cases h : x ∈ E
      · simpa [h, two_mul] using Nat.add_le_add (hall x hx) (hall x hx)
      · simpa [h] using hoff x hx h
    _ = Q*(rows.card + E.card) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, hfilter]
      simp [Nat.mul_add, Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left Q (Nat.add_le_add_left hE _)
def differentBits {t : ℕ} (coordinates : F ↪ (Fin t → Bool)) (a b : F) : List Bool :=
  List.ofFn (fun i ↦ decide (coordinates a i ≠ coordinates b i))

theorem diff_has_true {t : ℕ} (coordinates : F ↪ (Fin t → Bool)) {a b : F} (h : a ≠ b) :
    true ∈ differentBits coordinates a b := by
  classical
  have distinct : coordinates a ≠ coordinates b := fun e ↦ h (coordinates.injective e)
  have witness : ∃ i, coordinates a i ≠ coordinates b i := by
    by_contra! hh
    exact distinct (funext hh)
  obtain ⟨i,hi⟩ := witness
  apply List.mem_ofFn.mpr
  exact ⟨i, by simp [hi]⟩

/-- Every row can choose its own menu polynomial and its own sign. The fixed
coordinate injection is supplied by any binary basis of the finite field.
No row-hit hypotheses are required of the predictor. -/
theorem signed_menu {t d : ℕ} (coordinates : F ↪ (Fin t → Bool))
    (rows : Finset F) (menu : Finset F[X]) (p : F[X]) (choose : F → F[X]) (sign : F → Bool)
    (hp : p.natDegree ≤ d) (hm : ∀ r ∈ menu, p ≠ r ∧ r.natDegree ≤ d)
    (selects : ∀ x ∈ rows, choose x ∈ menu) :
    2 * (∑ x ∈ rows, maskHits (differentBits coordinates (p.eval x) ((choose x).eval x)) (sign x))
    ≤ 2^t * (rows.card+menu.card*d) := by
  apply stitched_budget rows menu p d (2^t) _ hp hm
  · intro x hx
    simpa [differentBits] using
      maskHits_le (differentBits coordinates (p.eval x) ((choose x).eval x)) (sign x)
  · intro x hx outside
    have ne : p.eval x ≠ (choose x).eval x := by
      intro he
      apply outside
      exact Finset.mem_biUnion.mpr ⟨choose x, selects x hx, Finset.mem_filter.mpr ⟨hx,he⟩⟩
    have eq := half_of_different _ (diff_has_true coordinates ne) (sign x)
    simpa [differentBits] using le_of_eq eq
end Field

theorem perturbed (raw observed E Q m d : ℕ)
    (h : 2*raw ≤ Q*(Q+m*d)) (he : observed ≤ raw+E) :
    2*observed ≤ Q*(Q+m*d)+2*E := by omega

/-- The algebraic final step of the Gram bound for L aligned unit vectors. -/
theorem list_cap {L Q d ρ : ℝ} (hL : 0 < L) (hgap : d < ρ^2*Q)
    (gram : L^2*ρ^2*Q ≤ L*Q + L*(L-1)*d) :
    L ≤ (Q-d)/(ρ^2*Q-d) := by
  apply (le_div_iff₀ (sub_pos.mpr hgap)).mpr
  by_contra! h
  have bad := mul_lt_mul_of_pos_left h hL
  nlinarith only [bad, gram]

/-- This form of the two-polynomial interpolation identity works in every ring.
In characteristic two the subtraction in the constant term is addition. -/
theorem two_word_row {R : Type*} [CommRing R] (p r v : R) (hv : v=p ∨ v=r) :
    v*(p+r)-p*r = v^2 := by
  rcases hv with h | h <;> rw [h] <;> ring

theorem recover_two_roots {R : Type*} [CommRing R] [IsDomain R] (p r v : R) :
    v^2-v*(p+r)+p*r=0 ↔ v=p ∨ v=r := by
  constructor
  · intro hv
    have hz : (v-p)*(v-r)=0 := by linear_combination hv
    rcases mul_eq_zero.mp hz with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  · rintro (rfl | rfl) <;> ring

#print axioms half_of_different
#print axioms menu_collision_card
#print axioms stitched_budget
#print axioms signed_menu
#print axioms list_cap
#print axioms recover_two_roots
end PascalPrediction.Coding
