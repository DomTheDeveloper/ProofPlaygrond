import Research.SquareCollisionCount
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring

/-!
# A certified window for evaluating the square-collision count

By Dom the Developer.

For a positive modulus the initial Fermat center is one more than the floor
square root of its predecessor. The budget below is the largest included
offset, so a budget of zero tests the initial center once.
-/

namespace Research.SquareCollisionCount

private theorem midpoint_identity {p q : Nat} (hop : Odd p) (hoq : Odd q) (hpq : p ≤ q) :
    ((p+q)/2)^2 = p*q + ((q-p)/2)^2 := by
  obtain ⟨u,hu⟩ := hop
  obtain ⟨v,hv⟩ := hoq
  have hgap : p + 2*((q-p)/2) = q := by omega
  have hmid : (p+q)/2 = p + (q-p)/2 := by omega
  calc
    ((p+q)/2)^2 = (p+(q-p)/2)^2 := by rw [hmid]
    _ = p*(p+2*((q-p)/2)) + ((q-p)/2)^2 := by ring
    _ = p*q + ((q-p)/2)^2 := by rw [hgap]

/-- First tested center, valid for the positive moduli under consideration. -/
def firstCenter (n : Nat) : Nat := (n-1).sqrt+1

private theorem firstCenter_le_iff {n a : Nat} (hn : 0 < n) :
    firstCenter n ≤ a ↔ n ≤ a^2 := by
  unfold firstCenter
  have h := @Nat.sqrt_lt' (n-1) a
  omega

/-- Exact factor-gap threshold for reaching the nontrivial midpoint within the window. -/
theorem midpoint_in_window_iff {p q T : Nat} (hp : 0 < p) (hq : 0 < q)
    (hop : Odd p) (hoq : Odd q) (hpq : p ≤ q) :
    (∃ i ≤ T, firstCenter (p*q)+i = (p+q)/2) ↔
      ((q-p)/2)^2 ≤ (firstCenter (p*q)+T)^2 - p*q := by
  have hn := Nat.mul_pos hp hq
  have hmid := midpoint_identity hop hoq hpq
  have hstart : firstCenter (p*q) ≤ (p+q)/2 := (firstCenter_le_iff hn).mpr (by omega)
  have hend : p*q ≤ (firstCenter (p*q)+T)^2 := (firstCenter_le_iff hn).mp (by omega)
  have hsq : (p+q)/2 ≤ firstCenter (p*q)+T ↔
      ((p+q)/2)^2 ≤ (firstCenter (p*q)+T)^2 := by
    simp only [sq, Nat.mul_self_le_mul_self_iff]
  constructor
  · rintro ⟨i,hi,he⟩
    have := hsq.mp (show (p+q)/2 ≤ firstCenter (p*q)+T by omega)
    omega
  · intro h
    have := hsq.mpr (by omega)
    exact ⟨(p+q)/2-firstCenter (p*q), by omega, by omega⟩

/-- A gap bound that avoids the initial square-root rounding slack. -/
theorem midpoint_in_window_of_gap {p q T : Nat} (hp : 0 < p) (hq : 0 < q)
    (hop : Odd p) (hoq : Odd q) (hpq : p ≤ q)
    (h : ((q-p)/2)^2 ≤ 2*firstCenter (p*q)*T + T^2) :
    ∃ i ≤ T, firstCenter (p*q)+i = (p+q)/2 := by
  apply (midpoint_in_window_iff hp hq hop hoq hpq).mpr
  have hs := (firstCenter_le_iff (Nat.mul_pos hp hq)).mp (le_refl (firstCenter (p*q)))
  have e : (firstCenter (p*q)+T)^2 =
      (firstCenter (p*q))^2 + (2*firstCenter (p*q)*T+T^2) := by ring
  omega

/-- The accepted center yields the exact count with one multiplication by four. -/
theorem midpoint_count {p q : Nat} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hop : Odd p) (hoq : Odd q) (hne : p ≠ q) :
    count (p*q) = 4*(p*q)+1 - 4*((p+q)/2) := by
  have h := count_plus_twice_sum hp hq hop hoq hne
  obtain ⟨u,hu⟩ := hop
  obtain ⟨v,hv⟩ := hoq
  omega

/-- The bounded window contains an exact count precisely at the stated gap threshold. -/
theorem window_contains_count_iff {p q T : Nat} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hop : Odd p) (hoq : Odd q) (hpq : p < q) :
    (∃ i ≤ T, count (p*q) + 4*(firstCenter (p*q)+i) = 4*(p*q)+1) ↔
      ((q-p)/2)^2 ≤ (firstCenter (p*q)+T)^2 - p*q := by
  rw [← midpoint_in_window_iff hp.pos hq.pos hop hoq hpq.le]
  have h := count_plus_twice_sum hp hq hop hoq hpq.ne
  obtain ⟨u,hu⟩ := hop
  obtain ⟨v,hv⟩ := hoq
  constructor <;> rintro ⟨i,hi,he⟩ <;> exact ⟨i, hi, by omega⟩

private theorem factors_sum {p q u v : Nat} (hp : p.Prime) (hq : q.Prime)
    (hu : 1 < u) (hv : 1 < v) (h : u*v=p*q) : u+v=p+q := by
  have left {x y : Nat} (hy : 1 < y) (hxy : x*y=p*q) (hd : p ∣ x) : x=p ∧ y=q := by
    obtain ⟨k,rfl⟩ := hd
    have e : k*y=q := Nat.mul_left_cancel hp.pos (by simpa [Nat.mul_assoc] using hxy)
    have hdiv : y ∣ q := e ▸ Nat.dvd_mul_left y k
    have eq := ((Nat.dvd_prime hq).mp hdiv).resolve_left (by omega)
    exact ⟨Nat.mul_right_cancel (show 0<y by omega) (by simpa [eq] using hxy), eq⟩
  have hdiv : p ∣ u*v := h.symm ▸ Nat.dvd_mul_right p q
  rcases hp.dvd_mul.mp hdiv with hdiv | hdiv
  · obtain ⟨rfl,rfl⟩ := left hv h hdiv
    rfl
  · obtain ⟨rfl,rfl⟩ := left hu ((Nat.mul_comm v u).trans h) hdiv
    exact Nat.add_comm _ _

/-- A nontrivial integral factor pair certifies the candidate Fermat center. -/
def centerAccepts (n a : Nat) : Bool :=
  let b := (a^2 - n).sqrt
  decide (1 < a-b ∧ (a-b)*(a+b) = n)

theorem centerAccepts_iff {p q a : Nat} (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (hpq : p ≤ q) :
    centerAccepts (p*q) a = true ↔ a = (p+q)/2 := by
  let b := (a^2 - p*q).sqrt
  change decide (1 < a-b ∧ (a-b)*(a+b)=p*q) = true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨hu,h⟩
    have := factors_sum hp hq hu (show 1 < a+b by omega) h
    omega
  · intro h
    have he := midpoint_identity hop hoq hpq
    have hb : b = (q-p)/2 := by
      dsimp [b]
      rw [h, he, Nat.add_sub_cancel_left, Nat.sqrt_eq']
    obtain ⟨u,hu⟩ := hop
    obtain ⟨v,hv⟩ := hoq
    have ha : a-b=p := by omega
    have hc : a+b=q := by omega
    simpa only [ha,hc,and_true] using hp.one_lt

/-- Exact bounded calculation from the modulus and largest included offset. -/
def boundedFermatCount (n T : Nat) : Option Nat :=
  let start := firstCenter n
  ((List.range (T+1)).find? (fun i => centerAccepts n (start+i))).map
    (fun i => 4*n+1 - 4*(start+i))

/-- Both output correctness and the exact success condition for the executable scan. -/
theorem boundedFermatCount_spec {p q T c : Nat} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hop : Odd p) (hoq : Odd q) (hpq : p < q) :
    boundedFermatCount (p*q) T = some c ↔
      ((q-p)/2)^2 ≤ (firstCenter (p*q)+T)^2 - p*q ∧ c = count (p*q) := by
  rw [← midpoint_in_window_iff hp.pos hq.pos hop hoq hpq.le]
  let test := fun i => centerAccepts (p*q) (firstCenter (p*q)+i)
  have hit (i : Nat) : test i = true ↔ firstCenter (p*q)+i = (p+q)/2 :=
    centerAccepts_iff hp hq hop hoq hpq.le
  unfold boundedFermatCount
  change Option.map _ ((List.range (T+1)).find? test) = some c ↔ _
  cases hf : (List.range (T+1)).find? test with
  | none =>
    simp only [Option.map_none, reduceCtorEq, false_iff, not_and]
    rintro ⟨i,hi,he⟩
    exact False.elim ((List.find?_eq_none.mp hf i (List.mem_range.mpr (by omega))) ((hit i).mpr he))
  | some i =>
    have hi : i < T+1 := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have he := (hit i).mp (List.find?_some hf)
    have hw : ∃ j ≤ T, firstCenter (p*q)+j=(p+q)/2 := ⟨i, by omega, he⟩
    rw [and_iff_right hw]
    simp only [Option.map_some, Option.some.injEq, he, ← midpoint_count hp hq hop hoq hpq.ne]
    exact eq_comm

end Research.SquareCollisionCount
