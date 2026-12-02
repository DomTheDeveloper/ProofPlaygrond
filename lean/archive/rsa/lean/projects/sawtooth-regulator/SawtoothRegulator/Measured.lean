module

public import SawtoothRegulator.Curves
public import SawtoothRegulator.Weights

@[expose] public section

set_option exponentiation.threshold 1024
namespace SawtoothRegulator.Measured

/-- Four successive midpoint decisions. L is zero and R is one, most significant first. -/
def turns : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | k+1, low, high, p =>
      let m := (low+high)/2
      if p≤m then turns k low m p else 2^k+turns k (m+1) high p

structure FactorRow where
  N : ℕ
  p : ℕ
  q : ℕ
  path : ℕ
  cohort : ℕ

def checkRow (r : FactorRow) : Bool := decide
    (1<r.q ∧ r.q<r.p ∧ r.p*r.q=r.N ∧ r.N.log2=2047 ∧ r.p.log2=1023 ∧ r.q.log2=1023 ∧
      turns 4 (r.N.sqrt+1) (2^1024-1) r.p=r.path)

structure Weight where
  u : ℤ
  v : ℤ
  j : ℕ

def vanishes (w : Weight) (N a : ℤ) : Bool :=
  decide (w.j≤495 ∧ 2^w.j ∣ w.u*a^2-w.v*N)

theorem suffix_square {p a : ℤ} (h : (2:ℤ)^494 ∣ p-a) : (2:ℤ)^495 ∣ p^2-a^2 := by
  obtain ⟨t,ht⟩ := h
  have hp : p=a+2^494*t := by linarith only [ht]
  rw [hp]
  refine ⟨a*t+2^493*t^2, ?_⟩
  ring_nf

/-- The empirical premise is the absence of a factor in each complete valuation lane.
The finite suffix lists and their modular implication are checked separately. -/
theorem exclude_suffix {N p q a : ℤ} {runs : List Weight}
    (odd : ∀ w∈runs, IsCoprime ((2:ℤ)^w.j) p)
    (Npq : N=p*q) (sieve : ∀ w∈runs, ¬(2:ℤ)^w.j∣w.u*p-w.v*q)
    (witness : (runs.any (fun w => vanishes w N a))=true) :
    ¬(2:ℤ)^494 ∣ p-a := by
  intro same
  obtain ⟨w,hw,h⟩ := List.any_eq_true.mp witness
  obtain ⟨hj,van⟩ := of_decide_eq_true h
  have sq := (pow_dvd_pow 2 hj).trans (suffix_square same)
  apply sieve w hw
  apply (suffix_equivalence (odd w hw)).mp
  rw [← Npq]
  convert dvd_add (dvd_mul_of_dvd_right sq w.u) van using 1; ring

def squareFreeResidue (ell : ℕ) (z : ℤ) : Bool :=
  (List.range ell).all fun t => decide (((t:ℤ)^2-z)%(ell:ℤ) ≠ 0)

theorem not_square_of_residue {ell : ℕ} {z : ℤ} (he : 0<ell) (reject : squareFreeResidue ell z=true) :
    ¬IsSquare z := by
  rintro ⟨x,rfl⟩
  let t := x%(ell:ℤ)
  have hep : (0:ℤ)<ell := by exact_mod_cast he
  have h0 : 0≤t := Int.emod_nonneg _ (by omega)
  have h1 : t<(ell:ℤ) := Int.emod_lt_of_pos _ hep
  have hcast : (t.toNat:ℤ)=t := Int.toNat_of_nonneg h0
  have h := of_decide_eq_true (List.all_eq_true.mp reject t.toNat (List.mem_range.mpr (by omega)))
  apply h
  rw [hcast, pow_two]
  have eq : t ≡ x [ZMOD (ell:ℤ)] := by change (x%_)%_ = _; simp
  have eq' := (eq.mul eq).sub (Int.ModEq.refl (x*x))
  simpa [Int.ModEq] using eq'

end SawtoothRegulator.Measured
