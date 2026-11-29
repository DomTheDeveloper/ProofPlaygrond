import Bridge.Pascal

namespace Bridge

/-- The candidate contains p in its numerator and both factorials in its denominator are below p. -/
theorem dyadic_cell {p q s k : ℕ} (pp : p.Prime) (pq : q.Prime)
    (ps : p≤s) (sq : s<q) (kp : k<p) (pk : p≤2*k) :
    Nat.gcd (p*q) ((min s (2*k)).choose k)=p := by
  let U := min s (2*k)
  have pU : p≤U := le_min ps pk
  have Uq : U<q := lt_of_le_of_lt (min_le_left ..) sq
  have Uk : U≤2*k := min_le_right .. 
  have ku : k≤U := by omega
  have eq := Nat.choose_mul_factorial_mul_factorial ku
  have hf : p∣U.factorial := pp.dvd_factorial.mpr pU
  have hk : ¬p∣k.factorial := fun h => (by omega : ¬p≤k) (pp.dvd_factorial.mp h)
  have hk' : ¬p∣(U-k).factorial := fun h => (by omega : ¬p≤U-k) (pp.dvd_factorial.mp h)
  rw [← eq,pp.dvd_mul,pp.dvd_mul,or_iff_left hk',or_iff_left hk] at hf
  have hq : ¬q∣U.choose k := by
    intro h
    have h' : q∣U.factorial := by
      rw [← eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
    exact (by omega : ¬q≤U) (pq.dvd_factorial.mp h')
  rw [Nat.mul_comm p q]
  exact Nat.gcd_mul_of_coprime_of_dvd (pq.coprime_iff_not_dvd.mpr hq) hf

/-- At most bitlength(sqrt N) fully public binomial indices cover every distinct semiprime. -/
theorem dyadic_cover {p q : ℕ} (pp : p.Prime) (pq : q.Prime) (hpq : p<q) :
    let s := (p*q).sqrt
    ∃ j≤s.log2, Nat.gcd (p*q) ((min s (2*2^j)).choose (2^j))=p := by
  let s := (p*q).sqrt
  have ps : p≤s := Nat.le_sqrt.mpr (Nat.mul_le_mul_left p hpq.le)
  have sq : s<q := Nat.sqrt_lt.mpr (Nat.mul_lt_mul_of_pos_right hpq pq.pos)
  have pp₂ := pp.two_le
  let j := (p-1).log2
  have lk : 2^j≤p-1 := Nat.log2_self_le (by omega)
  have uk : p-1<2^j*2 := by simpa [j,pow_succ] using (Nat.lt_log2_self (n:=p-1))
  refine ⟨j,(Nat.le_log2 (by omega : s≠0)).mpr (by omega),?_⟩
  exact dyadic_cell pp pq ps sq (by omega) (by omega)

end Bridge
