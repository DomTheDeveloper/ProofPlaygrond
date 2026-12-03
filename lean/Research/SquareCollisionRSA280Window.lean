import Research.SquareCollisionPrefix

/-! # Conditional arithmetic certificate for the RSA-280 midpoint window

By Dom the Developer. The finite screen exclusion is the hypothesis supplied
by the reproducible sieve run. The numerical rounding inequalities are kernel checked.
-/

namespace Research.SquareCollisionCount.RSA280Window

def modulus : ℕ := 1790707753365795418841729699379193276395981524363782327873718589639655966058578374254964039644910359346857311359948708984278578450069871685344678652553655035251602806563637363071753327728754995053415389279785107516999221971781597724733184279534477239566789173532366357270583106789
def first : ℕ := 42316754995696390458380003904983624140069420419900676802287290539725136867026773625921440090103054407911474505172887234418796462843177291356
def length : ℕ := 68719476736
def gapBound : ℕ := 4823264670728278692037911208465634050217828537232556947115277843714892206164

theorem first_correct : firstCenter modulus = first := by
  have h₁ : (first-1)^2 < modulus := by decide +kernel
  have h₂ : modulus ≤ first^2 := by decide +kernel
  have h₃ : 0 < first := by decide +kernel
  have h₄ : 0 < modulus := by decide +kernel
  have H := @Nat.sqrt_lt' (modulus-1) first
  have L := @Nat.sqrt_lt' (modulus-1) (first-1)
  unfold firstCenter
  omega

theorem gap_of_screen {p q : ℕ} (hn : p*q=modulus) (hp : 0<p) (hq : 0<q)
    (op : Odd p) (oq : Odd q) (hpq : p ≤ q) (moduli : List ℕ)
    (hm : ∀ ℓ ∈ moduli, 0<ℓ)
    (screen : ∀ i < length, ¬ localCenterScreens modulus (first+i) moduli) :
    gapBound ≤ q-p := by
  have hs : ∀ i < length, ¬ localCenterScreens (p*q) (firstCenter (p*q)+i) moduli := by
    simpa only [hn,first_correct] using screen
  have hg := (excluded_local_prefix_bounds hp hq op oq hpq moduli hm hs).2
  rw [hn,first_correct] at hg
  have hlow : (gapBound/2-1)^2 < (first+length)^2-modulus := by decide +kernel
  have hh : 2*(gapBound/2)=gapBound := by decide +kernel
  obtain ⟨u,hu⟩ := op
  obtain ⟨v,hv⟩ := oq
  have he : q-p=2*((q-p)/2) := by omega
  have he' : (q-p)^2=4*((q-p)/2)^2 := calc
    _ = (2*((q-p)/2))^2 := congrArg (fun k : ℕ => k^2) he
    _ = _ := by ring
  by_contra! h
  have hhalf : (q-p)/2 ≤ gapBound/2-1 := by omega
  have hsq := Nat.pow_le_pow_left hhalf 2
  omega

end Research.SquareCollisionCount.RSA280Window
