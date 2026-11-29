import WeightBarrier

namespace SparseWitness
open OrderSearch

private theorem checked_prime {p : Nat} (lo : 2≤p)
    (check : ∀ d : Fin (p+1), d.val∣p → d.val=1 ∨ d.val=p) : Prime p := by
  refine ⟨lo,fun d dvd => ?_⟩
  have := Nat.le_of_dvd (by omega : 0<p) dvd
  exact check ⟨d,by omega⟩ dvd

private theorem checked_order {p t : Nat} (pos : 0<t) (one : 2^t%p=1)
    (check : ∀ i : Fin t, 2^i.val%p=1 ↔ i.val=0) : IsOrder p t := by
  refine ⟨pos,fun e => ?_⟩
  rw [period_remainder one e, Nat.dvd_iff_mod_eq_zero]
  exact check ⟨e%t,Nat.mod_lt _ pos⟩

private theorem normalized_sub {x d : Nat} (px : 0<x) (pd : 0<d) :
    (x-1)%d=(x%d+(d-1))%d := by
  rw [Nat.mod_add_mod,show x+(d-1)=(x-1)+d by omega,Nat.add_mod_right]

private abbrev testResidues (d i j off : Nat) :=
  (2^i%d*((2^j%d+off)%d))%d=0

private theorem add_test {d : Nat} (cycle : 2^12%d=1) (i j : Nat) :
    (d∣2^i*(2^j+1)) ↔ testResidues d (i%12) (j%12) 1 := by
  unfold testResidues
  rw [Nat.dvd_iff_mod_eq_zero,Nat.mul_mod,← Nat.mod_add_mod (2^j) d 1,
    period_remainder cycle i,period_remainder cycle j]

private theorem sub_test {d : Nat} (pos : 0<d) (cycle : 2^12%d=1) (i j : Nat) :
    (d∣2^i*(2^j-1)) ↔ testResidues d (i%12) (j%12) (d-1) := by
  unfold testResidues
  rw [Nat.dvd_iff_mod_eq_zero,Nat.mul_mod,normalized_sub (Nat.two_pow_pos j) pos,
    period_remainder cycle i,period_remainder cycle j]

private theorem indistinguishable {r s e : Nat} (h : r∣e ↔ s∣e) : ¬Separates r s e := by
  rintro (⟨yes,no⟩|⟨yes,no⟩)
  · exact no (h.mp yes)
  · exact no (h.mpr yes)

/-- No shifted sum or difference of two powers of two splits 5609; exponent
35=32+2+1 does. The finite table compares two 12-element cycles. -/
theorem signed_miss_5609 :
    Hit 71 79 35 ∧ ∀ i j : Nat,
      ¬Hit 71 79 (2^i*(2^j+1)) ∧ ¬Hit 71 79 (2^i*(2^j-1)) := by
  have pc : Prime 71 := checked_prime (by decide) (by decide)
  have qc : Prime 79 := checked_prime (by decide) (by decide)
  have ro : IsOrder 71 35 := checked_order (by decide) (by decide) (by decide)
  have so : IsOrder 79 39 := checked_order (by decide) (by decide) (by decide)
  have periods : 2^12%35=1 ∧ 2^12%39=1 := by decide
  have table : ∀ i j : Fin 12,
      (testResidues 35 i j 1 ↔ testResidues 39 i j 1) ∧
      (testResidues 35 i j 34 ↔ testResidues 39 i j 38) := by decide
  refine ⟨by unfold Hit; decide,?_⟩
  intro i j
  have row := table ⟨i%12,Nat.mod_lt _ (by decide)⟩ ⟨j%12,Nat.mod_lt _ (by decide)⟩
  have lift := hit_iff_separates pc qc (by decide) ro so
  constructor
  · rw [lift]; apply indistinguishable
    exact (add_test periods.1 i j).trans (row.1.trans (add_test periods.2 i j).symm)
  · rw [lift]; apply indistinguishable
    exact (sub_test (by decide) periods.1 i j).trans (row.2.trans (sub_test (by decide) periods.2 i j).symm)

end SparseWitness
#print axioms SparseWitness.signed_miss_5609
