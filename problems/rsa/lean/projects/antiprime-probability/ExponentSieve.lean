import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.ByContra

/-! Exact design of exponent identity tests on a divisor valuation box. -/
namespace Antiprime.ExponentSieve

variable {ι : Type*} [DecidableEq ι]

abbrev Box (k : ι → ℕ) := (i : ι) → Fin (k i + 1)

/-- A test at t accepts the order vector x exactly when x ≤ t coordinatewise. -/
def accepts {k : ι → ℕ} (x t : Box k) : Prop := ∀ i, (x i).val ≤ (t i).val

/-- All coordinates are maximal except i, which is clipped at level r. -/
def cap (k : ι → ℕ) (i : ι) (r : ℕ) : Box k := fun s =>
  if s = i then ⟨min r (k s), by omega⟩ else Fin.last (k s)

private theorem cap_at (k : ι → ℕ) (i : ι) {r : ℕ} (h : r ≤ k i) :
    (cap k i r i).val = r := by simp [cap, h]

private theorem cap_off (k : ι → ℕ) {i s : ι} (h : s ≠ i) (r : ℕ) :
    (cap k i r s).val = k s := by simp [cap, h]

theorem accepts_cap_iff {k : ι → ℕ} (x : Box k) (i : ι) {r : ℕ} (h : r ≤ k i) :
    accepts x (cap k i r) ↔ (x i).val ≤ r := by
  constructor
  · intro hx
    simpa only [cap_at k i h] using hx i
  · intro hx s
    by_cases hs : s = i
    · subst s
      simpa only [cap_at k i h] using hx
    · rw [cap_off k hs]
      exact Nat.lt_succ_iff.mp (x s).isLt

def separates {k : ι → ℕ} (S : Finset (Box k)) : Prop :=
  ∀ x y : Box k, (∀ t ∈ S, accepts x t ↔ accepts y t) → x = y

/-- The complete classification: every nonmaximal one-coordinate cap is forced,
and those caps alone suffice. -/
theorem separates_iff {k : ι → ℕ} (S : Finset (Box k)) :
    separates S ↔ ∀ (i : ι) (r : Fin (k i)), cap k i r.val ∈ S := by
  constructor
  · intro sep i r
    by_contra missing
    have rlt : r.val < k i := r.isLt
    have low := cap_at k i (Nat.le_of_lt rlt)
    have high := cap_at k i (Nat.succ_le_of_lt rlt)
    have equal := sep (cap k i r.val) (cap k i (r.val+1)) (by
      intro t ht
      constructor
      · intro hx
        have hcoord : r.val ≤ (t i).val := by simpa only [low] using hx i
        have strict : r.val < (t i).val := by
          by_contra! h
          have teq : t = cap k i r.val := by
            funext s
            apply Fin.ext
            by_cases hs : s = i
            · subst s
              rw [low]
              omega
            · rw [cap_off k hs]
              have a := hx s
              rw [cap_off k hs] at a
              have b := (t s).isLt
              omega
          exact missing (teq ▸ ht)
        intro s
        by_cases hs : s = i
        · subst s
          simpa only [high] using Nat.succ_le_of_lt strict
        · simpa only [cap_off k hs] using hx s
      · intro hx s
        by_cases hs : s = i
        · subst s
          have h := hx i
          rw [high] at h
          rw [low]
          omega
        · simpa only [cap_off k hs] using hx s)
    have contradiction := congrArg (fun (x : Box k) => (x i).val) equal
    rw [low, high] at contradiction
    omega
  · intro necessary x y agree
    have bound (a b : Box k) (ab : ∀ t ∈ S, accepts a t ↔ accepts b t) (i : ι) :
        (b i).val ≤ (a i).val := by
      by_contra! h
      have hle := (b i).isLt
      let r : Fin (k i) := ⟨(a i).val, by omega⟩
      have hr : (a i).val ≤ k i := by omega
      have yes := (accepts_cap_iff a i hr).2 le_rfl
      have hb := (ab _ (necessary i r)).1 yes
      have := (accepts_cap_iff b i hr).1 hb
      omega
    funext i
    apply Fin.ext
    exact Nat.le_antisymm (bound y x (fun t ht => (agree t ht).symm) i) (bound x y agree i)

def capOf (k : ι → ℕ) (v : (i : ι) × Fin (k i)) : Box k := cap k v.1 v.2.val

theorem capOf_injective (k : ι → ℕ) : Function.Injective (capOf k) := by
  rintro ⟨i,r⟩ ⟨s,u⟩ eq
  have hi := congrArg (fun (x : Box k) => (x i).val) eq
  change (cap k i r.val i).val = (cap k s u.val i).val at hi
  rw [cap_at k i (Nat.le_of_lt r.isLt)] at hi
  by_cases ix : i = s
  · subst s
    rw [cap_at k i (Nat.le_of_lt u.isLt)] at hi
    obtain rfl := Fin.ext hi
    rfl
  · rw [cap_off k ix] at hi
    exact (Nat.ne_of_lt r.isLt hi).elim

variable [Fintype ι]

/-- The unique least family under inclusion; sets of repeated tests cannot improve it. -/
noncomputable def canonical (k : ι → ℕ) : Finset (Box k) :=
  Finset.univ.image (capOf k)

theorem canonical_subset_iff {k : ι → ℕ} (S : Finset (Box k)) :
    canonical k ⊆ S ↔ separates S := by
  rw [separates_iff]
  constructor
  · intro h i r
    apply h
    exact Finset.mem_image.mpr ⟨⟨i,r⟩, Finset.mem_univ _, rfl⟩
  · intro h v hv
    obtain ⟨⟨i,r⟩, _, rfl⟩ := Finset.mem_image.mp hv
    exact h i r

theorem canonical_size (k : ι → ℕ) : (canonical k).card = ∑ i, k i := by
  rw [canonical, Finset.card_image_of_injective _ (capOf_injective k), Finset.card_univ,
    Fintype.card_sigma]
  simp

theorem minimum_tests (k : ι → ℕ) :
    separates (canonical k) ∧ (canonical k).card = ∑ i, k i ∧
    ∀ S : Finset (Box k), separates S → (∑ i, k i) ≤ S.card := by
  refine ⟨(canonical_subset_iff _).1 (by rfl), canonical_size k, ?_⟩
  intro S hs
  rw [← canonical_size]
  exact Finset.card_le_card ((canonical_subset_iff S).2 hs)

end Antiprime.ExponentSieve
