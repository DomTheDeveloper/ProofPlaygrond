import Lean.Elab.Tactic.Omega

namespace ExactCountCore

def exampleN : Nat := 2326981664014727582718789409779272096176399345327619480698638841

private def possible (r : Nat) : Bool :=
  (r * ((49686 + 65537 - r) % 65537)) % 65537 == 15849

private def rows : List Nat := List.range 257

-- Every residue has the form 256*i+j with 0 ≤ i ≤ 256 and 0 ≤ j < 256.
-- Checking slightly beyond the last residue is harmless if values are reduced.
private def blocked (i : Nat) : Bool :=
  (List.range 256).any fun j => possible ((256*i+j) % 65537)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 6000000 in
private theorem noHits : rows.any blocked = false := by native_decide

private theorem impossible (r : Nat) (h : r < 65537) : possible r = false := by
  cases e : possible r with
  | false => rfl
  | true =>
    have hi : r / 256 ∈ rows := by
      apply List.mem_range.mpr
      omega
    have hj : r % 256 ∈ List.range 256 := List.mem_range.mpr (by omega)
    have he : (256 * (r/256) + r%256) % 65537 = r := by omega
    have hb : blocked (r/256) = true := by
      apply List.any_eq_true.mpr
      exact ⟨r%256, hj, by rw [he]; exact e⟩
    have hall : rows.any blocked = true := List.any_eq_true.mpr ⟨r/256, hi, hb⟩
    rw [noHits] at hall
    contradiction

theorem exactBitOfAnyFactorPair (p q : Nat) (h : p*q = exampleN) :
    (((p+1)*(q+1)) % 65537) / 65536 = 0 := by
  have hpq : (p*q)%65537 = 15849 := by rw [h]; decide
  have hprod : ((p%65537)*(q%65537))%65537 = 15849 := by rw [← Nat.mul_mod]; exact hpq
  have hlt : ((p+1)*(q+1)) % 65537 < 65537 := Nat.mod_lt _ (by decide)
  have hn : ((p+1)*(q+1)) % 65537 ≠ 65536 := by
    intro hs
    have hexp : (p+1)*(q+1) = p*q+p+q+1 := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
      omega
    rw [hexp] at hs
    have hq : q%65537 = (49686 + 65537 - p%65537) % 65537 := by omega
    have hno := impossible (p%65537) (by omega)
    unfold possible at hno
    rw [← hq, hprod] at hno
    contradiction
  omega

#print axioms exactBitOfAnyFactorPair
end ExactCountCore

