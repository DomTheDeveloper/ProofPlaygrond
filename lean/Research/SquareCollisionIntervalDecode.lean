import Research.SquareCollisionDecoder
import Research.SquareCollisionFermat

/-!
# Exact recovery from an additive interval for the collision count

By Dom the Developer.

Only candidates with the known low three bits are tested. Each candidate
uses one integer square root and arithmetic on the supplied integers.
-/

namespace Research.SquareCollisionCount

/-- Verify a candidate by reconstructing its center and checking a proper
factor pair by multiplication. The sum check rejects invalid residues and
values above the arithmetic bound. -/
def countCandidate (n c : Nat) : Bool :=
  let a := (4*n+1-c)/4
  decide (c+4*a=4*n+1) && centerAccepts n a

theorem countCandidate_iff {p q c : Nat} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hop : Odd p) (hoq : Odd q) (hpq : p<q) :
    countCandidate (p*q) c = true ↔ c = count (p*q) := by
  simp only [countCandidate, Bool.and_eq_true, decide_eq_true_eq,
    centerAccepts_iff hp hq hop hoq hpq.le]
  have h := count_plus_twice_sum hp hq hop hoq hpq.ne
  obtain ⟨u,hu⟩ := hop
  obtain ⟨v,hv⟩ := hoq
  omega

/-- First candidate at least the lower endpoint in the public residue class. -/
def intervalStart (n lo : Nat) : Nat :=
  lo + (((2*n-1)%8 + 8 - lo%8)%8)

/-- Number of compatible candidates, including either endpoint when eligible. -/
def intervalLength (n lo hi : Nat) : Nat :=
  if intervalStart n lo ≤ hi then (hi-intervalStart n lo)/8+1 else 0

theorem intervalLength_le (n lo hi : Nat) :
    intervalLength n lo hi ≤ (hi-lo)/8+1 := by
  unfold intervalLength intervalStart
  split <;> omega

private theorem index_in_interval {n lo hi c : Nat} :
    (∃ i < intervalLength n lo hi, intervalStart n lo + 8*i = c) ↔
      lo≤c ∧ c≤hi ∧ c%8=(2*n-1)%8 := by
  have hlo : lo ≤ intervalStart n lo := Nat.le_add_right _ _
  have hhi : intervalStart n lo < lo+8 := by unfold intervalStart; omega
  have hmod : intervalStart n lo % 8 = (2*n-1)%8 := by unfold intervalStart; omega
  unfold intervalLength
  split
  · constructor
    · rintro ⟨i,hi',hh⟩
      omega
    · rintro ⟨_,_,_⟩
      exact ⟨(c-intervalStart n lo)/8, by omega, by omega⟩
  · constructor
    · rintro ⟨i,hi',_⟩
      omega
    · rintro ⟨_,_,_⟩
      omega

/-- Exact candidate search over the supplied closed interval. -/
def intervalCount (n lo hi : Nat) : Option Nat :=
  let value := fun i => intervalStart n lo + 8*i
  ((List.range (intervalLength n lo hi)).find? (fun i => countCandidate n (value i))).map value

/-- The search returns the unique true count exactly when it is inside the interval. -/
theorem intervalCount_spec {p q lo hi c : Nat} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hop : Odd p) (hoq : Odd q) (hpq : p<q) :
    intervalCount (p*q) lo hi = some c ↔ lo≤c ∧ c≤hi ∧ c=count (p*q) := by
  let n := p*q
  let value := fun i => intervalStart n lo + 8*i
  let test := fun i => countCandidate n (value i)
  have hit (i : Nat) : test i = true ↔ value i = count (p*q) :=
    countCandidate_iff hp hq hop hoq hpq
  have low := count_mod_eight hp hq hop hoq hpq.ne
  change Option.map value ((List.range (intervalLength n lo hi)).find? test) = some c ↔ _
  cases hf : (List.range (intervalLength n lo hi)).find? test with
  | none =>
    simp only [Option.map_none, reduceCtorEq, false_iff]
    rintro ⟨hlo,hhi,rfl⟩
    obtain ⟨j,hj,hjv⟩ := index_in_interval.mpr ⟨hlo,hhi,low⟩
    exact (List.find?_eq_none.mp hf j (List.mem_range.mpr hj)) ((hit j).mpr hjv)
  | some i =>
    have hi' := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have he := (hit i).mp (List.find?_some hf)
    have bounds := (index_in_interval.mp (show ∃ j < intervalLength n lo hi,
      intervalStart n lo + 8*j = value i from ⟨i,hi',rfl⟩))
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨bounds.1,bounds.2.1,he⟩
    · rintro ⟨_,_,hc⟩
      exact he.trans hc.symm

/-- A count estimate with additive error at most E can be corrected exactly. -/
theorem intervalCount_of_estimate {p q m E : Nat} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hop : Odd p) (hoq : Odd q) (hpq : p<q)
    (hlo : m ≤ count (p*q) + E) (hhi : count (p*q) ≤ m + E) :
    intervalCount (p*q) (m-E) (m+E) = some (count (p*q)) ∧
      intervalLength (p*q) (m-E) (m+E) ≤ E/4+1 := by
  constructor
  · exact (intervalCount_spec hp hq hop hoq hpq).mpr ⟨by omega, hhi, rfl⟩
  · have := intervalLength_le (p*q) (m-E) (m+E)
    omega

end Research.SquareCollisionCount
