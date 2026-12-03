import EisensteinBudget
import BudgetThreshold
import PublicBounds

/-! # Discriminant −3 with an input-only schedule on the actual norm-one points -/
namespace Antiprime.Eisenstein

/-- The public Jacobi exponent for D = −3. -/
def probeExponent (N : ℕ) := ((N:ℤ) - jacobiSym (-3) N).natAbs

/-- Complement of the proportion of actual uniform group pairs missing all
literal checkpoints. The parameters in this function depend only on N and L. -/
noncomputable def successAt (G H : Type*) [CommGroup G] [CommGroup H] (N L : ℕ) : ℚ :=
  let E := probeExponent N
  let steps := PublicBounds.groupedSchedule L
  1 - (Nat.card {z : G×H // ¬Chain.wins z.1 z.2 (ordCompl[2] E) (E.factorization 2) steps} : ℚ) /
        Nat.card (G×H)

private theorem signs_pm (p : ℕ) [Fact p.Prime] (hp2 : p≠2) (hp3 : p≠3) :
    legendreSym p (-3) = 1 ∨ legendreSym p (-3) = -1 :=
  (sign_by_mod_three p hp2 hp3).imp And.right And.right

/-- All group quantities below are discharged by the signed order identity,
the positive 2-adic valuation of the common group size, and the concrete grouped
schedule. Only the two usual local-group cardinalities are supplied externally. -/
theorem actual_covered_probe (p q L : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hpq : q<p)
    (G H : Type*) [CommGroup G] [CommGroup H] [Finite G] [Finite H] [IsCyclic G] [IsCyclic H]
    (hG : Nat.card G = order q) (hH : Nat.card H = order p)
    (cover : order q/((order q).gcd (order p)) ∣ Budget.coveredLcm L) :
    (p ≠ q+2 → 3/4 ≤ successAt G H (p*q) L) ∧
    (Twin.twinSplit (p*q) = some (q,p) ∨ 3/4 ≤ successAt G H (p*q) L) := by
  let E := probeExponent (p*q)
  let s := E.factorization 2
  let u := E/2^s
  let g := (order q).gcd (order p)
  let e := g.factorization 2
  let h := g/2^e
  let a := order q/g
  let b := order p/g
  have ps := signs_pm p hp2 hp3
  have qs := signs_pm q hq2 hq3
  have hJ : jacobiSym (-3) (p*q) = legendreSym q (-3)*legendreSym p (-3) := by
    rw [jacobiSym.mul_right' _ (Fact.out : p.Prime).ne_zero (Fact.out : q.Prime).ne_zero,
      ←jacobiSym.legendreSym.to_jacobiSym,←jacobiSym.legendreSym.to_jacobiSym,mul_comm]
  have eId : E = (((q:ℤ)*p) - legendreSym q (-3)*legendreSym p (-3)).natAbs := by
    simp [E,probeExponent,hJ,mul_comm]
  have epos : E≠0 := by
    have q2 : 2 ≤ q := (Fact.out : q.Prime).two_le
    have p2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have n4 : 4 ≤ q*p := Nat.mul_le_mul q2 p2
    have pn : (4:ℤ) ≤ (q:ℤ)*p := by exact_mod_cast n4
    rw [eId]
    rcases ps with hp|hp <;> rcases qs with hq|hq <;> rw [hp,hq] <;> omega
  have hgs := Antiprimes.Residual.signed_gcd (q:ℤ) (p:ℤ) (legendreSym q (-3))
    (legendreSym p (-3)) qs ps
  have hdG : (order q).gcd E=g := by
    rw [eId]
    exact hgs.1
  have hdH : (order p).gcd E=g := by
    rw [eId]
    exact hgs.2
  have Eparts : u*2^s=E := (Nat.mul_comm ..).trans (Nat.ordProj_mul_ordCompl_eq_self E 2)
  have gparts : 2^e*h=g := Nat.ordProj_mul_ordCompl_eq_self g 2
  have gz : g≠0 := (Nat.gcd_pos_of_pos_left _ (order_properties q hq2 hq3).1).ne'
  have hu : Odd u := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two epos)
  have ho : Odd h := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two gz)
  have h2g : 2 ∣ g := dvd_trans (by decide : 2∣6) (six_dvd_gcd p q hp2 hp3 hq2 hq3)
  have he : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd Nat.prime_two gz h2g
  have hcop : a.Coprime b := Nat.coprime_div_gcd_div_gcd (Nat.pos_of_ne_zero gz)
  have gq : order q = g*a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)).symm
  have gp : order p = g*b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)).symm
  have apos : 0 < a := Nat.div_pos (Nat.gcd_le_left (order p) (order_properties q hq2 hq3).1) (Nat.pos_of_ne_zero gz)
  have bpos : 0 < b := Nat.div_pos (Nat.gcd_le_right (order q) (order_properties p hp2 hp3).1) (Nat.pos_of_ne_zero gz)
  have ht : p≠q+2 → 3/4 ≤ successAt G H (p*q) L := by
    intro nonTwin
    have hn : 2 ≤ a*b := by
      have hs := Nat.mul_pos apos bpos
      by_contra! c
      have hab : a*b=1 := by omega
      exact nonTwin ((equal_orders_iff_twins p q hp2 hp3 hq2 hq3 hpq).1
        (Twin.trivial_residual gq gp hab))
    have th := BudgetThreshold.actual_probability_threshold G H u s e h a b hu ho
      (by rw [hG,Eparts,gparts]; exact hdG)
      (by rw [hH,Eparts,gparts]; exact hdH)
      (by rw [hG,gparts]) (by rw [hH,gparts]) hcop (PublicBounds.groupedSchedule L)
      (PublicBounds.groupedSchedule_spec L).1 he hn
    apply th.1.mpr
    exact Or.inl (by rw [(PublicBounds.groupedSchedule_spec L).2]; exact cover)
  refine ⟨ht,?_⟩
  by_cases twin : p=q+2
  · exact Or.inl (Twin.precheck_hits (Fact.out : q.Prime).one_lt twin)
  · exact Or.inr (ht twin)

/-- At the ⌊(√N+1)/6⌋ budget one literal uniform probe has success ≥3/4
on every admissible non-twin; the public square check recovers all twins. -/
theorem actual_sqrt_probe (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hpq : q<p)
    (G H : Type*) [CommGroup G] [CommGroup H] [Finite G] [Finite H] [IsCyclic G] [IsCyclic H]
    (hG : Nat.card G = order q) (hH : Nat.card H = order p) :
    let L := (Nat.sqrt (p*q)+1)/6
    (p ≠ q+2 → 3/4 ≤ successAt G H (p*q) L) ∧
    (Twin.twinSplit (p*q) = some (q,p) ∨ 3/4 ≤ successAt G H (p*q) L) :=
  actual_covered_probe p q _ hp2 hp3 hq2 hq3 hpq G H hG hH
    (sqrt_budget p q hp2 hp3 hq2 hq3 hpq).2

/-- The corresponding guarantee for a product below 2^(2w). -/
theorem actual_width_probe (p q w : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hpq : q<p)
    (hw : p*q < 2^(2*w))
    (G H : Type*) [CommGroup G] [CommGroup H] [Finite G] [Finite H] [IsCyclic G] [IsCyclic H]
    (hG : Nat.card G = order q) (hH : Nat.card H = order p) :
    let L := 2^w/6
    (p ≠ q+2 → 3/4 ≤ successAt G H (p*q) L) ∧
    (Twin.twinSplit (p*q) = some (q,p) ∨ 3/4 ≤ successAt G H (p*q) L) :=
  actual_covered_probe p q _ hp2 hp3 hq2 hq3 hpq G H hG hH
    (even_width_budget p q w hp2 hp3 hq2 hq3 hpq hw).2

end Antiprime.Eisenstein
