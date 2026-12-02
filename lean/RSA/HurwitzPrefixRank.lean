import Std

/-! Counting a two-list convolution across its modular wrap. -/
namespace HurwitzPrefixRank

def below (z t : Int) : Int := if z < t then 1 else 0

theorem wrappedPair (m r z : Int) (hm : 0 < m) (hr : 0 ≤ r ∧ r ≤ m)
    (hz : 0 ≤ z ∧ z < 2*m) :
    below (z % m) r = below z r + below z (m+r) - below z m := by
  by_cases h : z < m
  · rw [Int.emod_eq_of_lt hz.1 h]
    simp only [below]
    repeat' split
    all_goals omega
  · have hmod : z % m = z-m := by
      calc
        z % m = ((z-m)+m) % m := by congr 1 <;> omega
        _ = (z-m) % m := by simp
        _ = z-m := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    simp only [below]
    repeat' split
    all_goals omega

def rank (xs : List Int) (t : Int) : Int :=
  (xs.map (fun x => below x t)).sum

theorem wrappedList (m r : Int) (hm : 0 < m) (hr : 0 ≤ r ∧ r ≤ m)
    (xs : List Int) (hx : ∀ z ∈ xs, 0 ≤ z ∧ z < 2*m) :
    rank (xs.map (fun z => z % m)) r =
      rank xs r + rank xs (m+r) - rank xs m := by
  induction xs with
  | nil => simp [rank]
  | cons z zs ih =>
    have hz := wrappedPair m r z hm hr (hx z (by simp))
    have tail := ih (fun a h => hx a (by simp [h]))
    simp only [rank, List.map_cons, List.sum_cons] at tail ⊢
    omega

/-- Existence of a full survivor turns a singleton superset into an exact certificate. -/
theorem singletonCertificate {α : Type} (parent full : α → Prop) (u : α)
    (unique : ∀ v, parent v ↔ v = u) (sub : ∀ v, full v → parent v)
    (existsFull : ∃ v, full v) : ∀ v, full v ↔ parent v := by
  obtain ⟨w, hw⟩ := existsFull
  have heq := (unique w).mp (sub w hw)
  subst w
  intro v
  constructor
  · exact sub v
  · intro hv
    simpa [(unique v).mp hv] using hw

end HurwitzPrefixRank
