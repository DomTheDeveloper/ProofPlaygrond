import FactoringLean.Local

namespace FactoringLean.Local

private theorem bounded_crt {A L : ℤ} (ha : 0<A) (hl : 0<L) (hc : IsCoprime A L)
    (r u lo : ℤ) : ∃ z : ℤ, lo≤z ∧ z<lo+A*L ∧ z≡r [ZMOD A] ∧ z≡u [ZMOD L] := by
  obtain ⟨a,b,hab⟩ := hc
  let t := r*(b*L)+u*(a*A)
  have hA : t ≡ r [ZMOD A] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨a*(r-u),?_⟩
    dsimp [t]
    nlinarith only [congrArg (fun v : ℤ => r*v) hab]
  have hL : t ≡ u [ZMOD L] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨b*(u-r),?_⟩
    dsimp [t]
    nlinarith only [congrArg (fun v : ℤ => u*v) hab]
  let z := lo+(t-lo)%(A*L)
  have ht : (t-lo)%(A*L) ≡ t-lo [ZMOD A*L] := Int.emod_emod ..
  have hzt : z≡t [ZMOD A*L] := by simpa [z] using ht.add_left lo
  have hp : 0<A*L := mul_pos ha hl
  refine ⟨z,by have := Int.emod_nonneg (t-lo) hp.ne'; dsimp [z]; omega,
    by have := Int.emod_lt_of_pos (t-lo) hp; dsimp [z]; omega,?_,?_⟩
  exact (Int.ModEq.of_dvd (dvd_mul_right A L) hzt).trans hA
  exact (Int.ModEq.of_dvd (dvd_mul_left L A) hzt).trans hL

/-- Prescribe the two ordinary size windows independently. One pair gives the guessed
even Pascal count modulo 2^s and passes every product constraint modulo the odd part L.
Both the local square tests and all locally coupled linear traces follow from that pair. -/
theorem every_count_in_windows (N w L lo hi : ℤ) (s : ℕ) (hw : Even w) (hl : 0<L)
    (hodd : Odd L) :
    let A := (2:ℤ)^s
    let M := A*L
    ∃ x y : ℤ, lo≤x ∧ x<lo+M ∧ hi≤y ∧ y<hi+M ∧
      x*y≡N [ZMOD M] ∧ 2*x-y+1≡w [ZMOD A] ∧ x≡1 [ZMOD L] ∧ y≡N [ZMOD L] := by
  let A := (2:ℤ)^s
  have hA : 0<A := by dsimp [A]; positivity
  obtain ⟨k,hk⟩ := hodd
  have hco : IsCoprime (2:ℤ) L := ⟨-k,1,by rw [hk]; ring⟩
  have hcop : IsCoprime A L := hco.pow_left
  let p := Row.decode N w s
  let q := 2*p+1-w
  obtain ⟨hpq,hw'⟩ := local_pair N w hw s
  change p*q≡N [ZMOD A] at hpq
  change 2*p-q+1=w at hw'
  obtain ⟨x,hx,hx',hxA,hxL⟩ := bounded_crt hA hl hcop p 1 lo
  obtain ⟨y,hy,hy',hyA,hyL⟩ := bounded_crt hA hl hcop q N hi
  have h₁ := (hxA.mul hyA).trans hpq
  have h₂ : x*y≡N [ZMOD L] := by simpa using hxL.mul hyL
  refine ⟨x,y,hx,hx',hy,hy',Int.modEq_iff_dvd.mpr
    (hcop.mul_dvd (Int.modEq_iff_dvd.mp h₁) (Int.modEq_iff_dvd.mp h₂)),?_,hxL,hyL⟩
  rw [←hw']
  exact (((hxA.mul_left 2).sub hyA).add_right 1)

theorem all_traces {N L x y : ℤ} (hx : x≡1 [ZMOD L]) (hy : y≡N [ZMOD L]) (a b : ℤ) :
    a*x+b*y ≡ a+b*N [ZMOD L] := by simpa using (hx.mul_left a).add (hy.mul_left b)

/-- At paper-scale precision the remaining 511 binary choices form the entire even class. -/
theorem even_word_count (j : ℕ) :
    ((Finset.range (2^j)).image (fun i : ℕ => 2*i)).card=2^j := by
  rw [Finset.card_image_of_injective _ (fun _ _ h => by omega),Finset.card_range]

end FactoringLean.Local
