import ArbitraryBudget
import CoveredGroups
import OrderArithmetic

/-! # Exact finite-budget probability on the original cyclic groups -/
namespace Antiprime.FiniteBudgetLaw

/-- Exact split probability for any finite sequence of prime-power blocks.
Independent uniform samples range over all of G×H. No covering hypothesis is imposed. -/
theorem success_probability (G H : Type*) [CommGroup G] [CommGroup H]
    [Finite G] [Finite H] [IsCyclic G] [IsCyclic H]
    (u s e h a b : ℕ) (hu : Odd u) (ho : Odd h)
    (hG : (Nat.card G).gcd (u*2^s) = 2^e*h)
    (hH : (Nat.card H).gcd (u*2^s) = 2^e*h)
    (hg : Nat.card G/(2^e*h)=a) (hb : Nat.card H/(2^e*h)=b)
    (hc : a.Coprime b) (steps : List ℕ) (hs : ∀ z ∈ steps, Stage.primePower z) :
    let K := steps.prod
    1 - (Nat.card {z : G×H // ¬Chain.wins z.1 z.2 u s steps} : ℚ)/Nat.card (G×H) =
      1 - (((a-a.gcd K : ℕ):ℚ)*((b-b.gcd K : ℕ):ℚ) + ((4:ℚ)^e+2)/(3*4^e))/(a*b) := by
  dsimp only
  let E := u*2^s
  let g := 2^e*h
  let K := steps.prod
  have hd : g ∣ E := by rw [show g = (Nat.card G).gcd E from hG.symm]; exact Nat.gcd_dvd_right _ _
  obtain ⟨hdu,hh,_⟩ := DyadicArithmetic.parts_of_dvd hd ho hu
  have gpos : 0 < g := Nat.mul_pos (by positivity) hh
  have imG : Nat.card (powMonoidHom E : G →* G).range = a := by
    rw [IsCyclic.card_powMonoidHom_range,hG,hg]
  have imH : Nat.card (powMonoidHom E : H →* H).range = b := by
    rw [IsCyclic.card_powMonoidHom_range,hH,hb]
  have cop : (Nat.card (powMonoidHom E : G →* G).range).Coprime
      (Nat.card (powMonoidHom E : H →* H).range) := by rw [imG,imH]; exact hc
  have cardG : Nat.card G = g*a := by
    have gd : g ∣ Nat.card G := by rw [show g = (Nat.card G).gcd E from hG.symm]; exact Nat.gcd_dvd_left _ _
    rw [←hg,Nat.mul_div_cancel' gd]
  have cardH : Nat.card H = g*b := by
    have gd : g ∣ Nat.card H := by rw [show g = (Nat.card H).gcd E from hH.symm]; exact Nat.gcd_dvd_left _ _
    rw [←hb,Nat.mul_div_cancel' gd]
  have endG : Nat.card G - (Nat.card G).gcd (E*K) = g*(a-a.gcd K) := by
    rw [OrderArithmetic.gcd_after_stage gpos hG,hg,cardG,Nat.mul_sub]
  have endH : Nat.card H - (Nat.card H).gcd (E*K) = g*(b-b.gcd K) := by
    rw [OrderArithmetic.gcd_after_stage gpos hH,hb,cardH,Nat.mul_sub]
  let J := Nat.card {z : G×H // CoveredGroups.jointMiss E u z}
  have count := CoveredGroups.count_jointMiss G H E u e h hu hh hdu hG hH
  have countQ : 3*(J:ℚ) = ((4:ℚ)^e+2)*(h*h) := by exact_mod_cast count
  have cq : (J:ℚ) = ((4:ℚ)^e+2)*(h*h)/3 := by linarith
  have nraw :
      Nat.card {z : G×H // ¬Chain.wins z.1 z.2 u s steps} =
      g*(a-a.gcd K)*(g*(b-b.gcd K))+J := by
    rw [←endG,←endH]
    exact ArbitraryBudget.card_misses G H u s steps cop hs
  have apos : a ≠ 0 := by
    intro az
    have := Nat.card_pos (α := G)
    simp [az] at cardG
    omega
  have bpos : b ≠ 0 := by
    intro bz
    have := Nat.card_pos (α := H)
    simp [bz] at cardH
    omega
  rw [nraw,Nat.card_prod,cardG,cardH]
  dsimp only [K,g]
  push_cast
  rw [cq]
  have hp : (4:ℚ)^e = ((2:ℚ)^e)^2 := by
    rw [show (4:ℚ)=2^2 by norm_num, ← pow_mul, mul_comm 2 e, pow_mul]
  rw [hp]
  field_simp [apos,bpos,hh.ne']

end Antiprime.FiniteBudgetLaw
