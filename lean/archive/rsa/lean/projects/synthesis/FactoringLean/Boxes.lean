import FactoringLean.LocalCRT

namespace FactoringLean.Local

/-- Product of the 53 odd primes from 3 through 251. -/
def auxiliary : ℤ := 32133165458954322436165317614053356655440093295804604057122379340449075183940351576262600371617210115

theorem in_high_bit_boxes (N w lo hi : ℤ) (hw : Even w) :
    ∃ x y : ℤ, lo≤x ∧ x<lo+2^846 ∧ hi≤y ∧ y<hi+2^846 ∧
      x*y≡N [ZMOD 2^512*auxiliary] ∧ 2*x-y+1≡w [ZMOD 2^512] := by
  obtain ⟨x,y,hx,hx',hy,hy',hp,hc,_,_⟩ := every_count_in_windows N w auxiliary lo hi 512 hw
    (by decide +kernel) (by decide +kernel)
  have hs : (2:ℤ)^512*auxiliary < 2^846 := by decide +kernel
  exact ⟨x,y,hx,by linarith only [hx',hs],hy,by linarith only [hy',hs],hp,hc⟩

end FactoringLean.Local
