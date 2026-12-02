import OMAStatements.S_oeis_a394543

/-!
# A first starter that misses every power of two

Conjecture by Ruud H. G. van Tol (OEIS A394543). The iteration and the sequence
of first starters are due to Kevin L. Schwartz and Christian N. K. Anderson.
Proof and formalization by Dom the Developer. The seven-step tail was also
reported by @nijv and the terminal-zero criterion by @romechenko.

The written disproof and two independent arithmetic checkers appeared in
DomTheDeveloper/math#285. Here the finite calculation is checked inside Lean.
A starter of lifetime eight is known. Below it, a survivor must pass through a
square or twice a square in its first two states. The tables check all such
states through the witness. Only 1682 and 7678441 can remain active after six
steps. The first is even, so a predecessor also has square shape. The second
terminates at zero. These facts disprove the proposed containment without
needing to identify every preimage of 7678441.
-/

namespace FirstStarterOrbit
open Finset OMA.S_oeis_a394543

theorem step_le_sub_two {x : ℕ} (hx : 2 < x) : step x ≤ x-2 := by
  have h0 : 2*x ≠ 0 := by omega
  have sub : ({1,2,x,2*x} : Finset ℕ) ⊆ (2*x).divisors := by
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    apply Nat.mem_divisors.mpr
    refine ⟨?_,h0⟩
    rcases hd with rfl|rfl|rfl|rfl <;> simp
  have bound := Finset.sum_le_sum_of_subset (f := id) sub
  have size : ({1,2,x,2*x} : Finset ℕ).sum id = 1+2+x+2*x := by
    simp [Finset.sum_insert, show 1 ≠ x by omega, show 1 ≠ 2*x by omega,
      show 2 ≠ x by omega, show 2 ≠ 2*x by omega, show x ≠ 2*x by omega]
    omega
  rw [size] at bound
  change 1+2+x+2*x ≤ (2*x).divisors.sum id at bound
  simp only [step, show x ≠ 0 by omega, ↓reduceIte]
  omega

theorem terminal_closed {x : ℕ} (h : x ≤ 2) : step x ≤ 2 := by
  interval_cases x <;> decide

theorem terminal_iterates {x : ℕ} (h : x ≤ 2) (k : ℕ) : step^[k] x ≤ 2 := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact terminal_closed ih

/-- The exponent of two in a positive integer is odd. -/
def OddTwoExponent (n : ℕ) : Prop :=
  ∃ k m : ℕ, Odd m ∧ n = 2^(2*k+1)*m

theorem triple_stops {n : ℕ} (h : 3 ∣ n) : step n ≤ 1 := by
  obtain ⟨k,rfl⟩ := h
  by_cases hk : k=0
  · simp [hk,step]
  have mem (d : ℕ) (hd : d ∣ 6) : d*k ∈ (2*(3*k)).divisors := by
    apply Nat.mem_divisors.mpr
    refine ⟨?_,by omega⟩
    obtain ⟨j,hj⟩ := hd
    exact ⟨j, by calc 2*(3*k) = 6*k := by ring
                        _ = (d*k)*j := by rw [hj]; ring⟩
  have sub : ({k,2*k,3*k,6*k} : Finset ℕ) ⊆ (2*(3*k)).divisors := by
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl
    · simpa using mem 1 (by decide)
    · exact mem 2 (by decide)
    · exact mem 3 (by decide)
    · exact mem 6 (by decide)
  have bound := Finset.sum_le_sum_of_subset (f := id) sub
  have val : ({k,2*k,3*k,6*k} : Finset ℕ).sum id = 12*k := by
    simp [Finset.sum_insert,show k ≠ 2*k by omega,show k ≠ 3*k by omega,
      show k ≠ 6*k by omega,show 2*k ≠ 3*k by omega,show 2*k ≠ 6*k by omega,
      show 3*k ≠ 6*k by omega]
    omega
  rw [val] at bound
  change 12*k ≤ (2*(3*k)).divisors.sum id at bound
  simp only [step, show 3*k ≠ 0 by omega, ↓reduceIte]
  omega

private theorem three_dvd_geom (k : ℕ) : 3 ∣ ∑ i ∈ range (2*k+2), (2:ℕ)^i := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t+2^(2*k+2),?_⟩
    rw [show 2*(k+1)+2 = (2*k+2+1)+1 by omega,sum_range_succ,sum_range_succ,ht,pow_succ]
    ring

/-- An even exponent of two makes the geometric factor of the divisor sum
divisible by three. -/
private theorem divisible_of_even_exponent {n : ℕ} (ha : 2 < step n) (h : ¬ OddTwoExponent n) :
    3 ∣ (2*n).divisors.sum id := by
  have hn : n ≠ 0 := by rintro rfl; simp [step] at ha
  obtain ⟨v,m,hm,hv⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have he : v = 2*(v/2) := by
    by_contra h'
    exact h ⟨v/2,m,hm,by rwa [show 2*(v/2)+1=v by omega]⟩
  let k := v/2
  have hv' : n = 2^(2*k)*m := by dsimp only [k]; rw [← he]; exact hv
  have h2m : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro hd
    have := (even_iff_two_dvd.mpr hd : Even m)
    exact (Nat.not_even_iff_odd.mpr hm) this)
  have mulid : 2*n=2^(2*k+1)*m := by rw [hv',pow_succ]; ring
  change 3 ∣ ∑ d ∈ (2*n).divisors, d
  rw [mulid,(h2m.pow_left (2*k+1)).sum_divisors_mul,
    ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
  exact dvd_mul_of_dvd_left (three_dvd_geom k) _

private theorem advance_of_divisible {n : ℕ} (ha : 2 < step n)
    (dvd : 3 ∣ (2*n).divisors.sum id) : step n % 3 = (n+1)%3 := by
  have hn : n ≠ 0 := by rintro rfl; simp [step] at ha
  obtain ⟨z,hz⟩ := dvd
  simp only [step, hn, ↓reduceIte, hz] at ha ⊢
  omega

private theorem divsum_of_two_mod_three {N : ℕ} (hn : N%3=2) :
    3 ∣ N.divisors.sum id := by
  have each (d : ℕ) (hd : d ∈ N.divisors) : 3 ∣ (d + N/d) := by
    have prod := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
    have rem := congrArg (fun a : ℕ => a%3) prod
    change (d*(N/d))%3 = N%3 at rem
    rw [Nat.mul_mod,hn] at rem
    have h₁ := Nat.mod_lt d (by decide : 0<3)
    have h₂ := Nat.mod_lt (N/d) (by decide : 0<3)
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod]
    interval_cases h : d%3 <;> interval_cases j : (N/d)%3 <;> simp_all
  have h := Finset.dvd_sum each
  rw [Finset.sum_add_distrib] at h
  have eq := Nat.sum_div_divisors N id
  change (∑ d ∈ N.divisors, N/d) = N.divisors.sum id at eq
  rw [eq] at h
  change 3 ∣ N.divisors.sum id + N.divisors.sum id at h
  omega

private theorem active_prev {x : ℕ} (h : 2 < step x) : 2 < x := by
  by_contra! hx
  exact (Nat.not_lt_of_ge (terminal_closed hx)) h

/-- A starter where divisibility by three of the divisor sum fails. -/
def ResetStarter (n : ℕ) : Prop :=
  n%3=2 ∧ OddTwoExponent n ∧ ¬ 3 ∣ (2*n).divisors.sum id

private theorem reset_of_exception {n : ℕ} (ha : 2 < step n)
    (h : ¬ 3 ∣ (2*n).divisors.sum id) : ResetStarter n := by
  have hr : n%3≠0 := by
    intro hz
    have := triple_stops (Nat.dvd_of_mod_eq_zero hz)
    omega
  have ho : n%3≠1 := by
    intro hz
    exact h (divsum_of_two_mod_three (show 2*n%3=2 by omega))
  exact ⟨by omega, by by_contra h'; exact h (divisible_of_even_exponent ha h'), h⟩

/-- If the third iterate is active, one of the first two inputs is 2 modulo
three, has odd valuation at two, and has divisor sum of twice the input
nonzero modulo three. -/
theorem reset_in_two {x : ℕ} (h : 2 < step^[3] x) :
    ResetStarter x ∨ ResetStarter (step x) := by
  change 2 < step (step (step x)) at h
  have h2 := active_prev h
  have h1 := active_prev h2
  by_contra! bad
  have d1 : 3 ∣ (2*x).divisors.sum id := by by_contra h'; exact bad.1 (reset_of_exception h1 h')
  have d2 : 3 ∣ (2*step x).divisors.sum id := by by_contra h'; exact bad.2 (reset_of_exception h2 h')
  have a := advance_of_divisible h1 d1
  have b := advance_of_divisible h2 d2
  have ex {y : ℕ} (hy : 2 < step y) : y%3 ≠ 0 := by
    intro e
    have := triple_stops (Nat.dvd_of_mod_eq_zero e)
    omega
  have r0 := ex h1
  have r1 := ex h2
  have r2 := ex h
  omega

/-- The two possible shapes of a predecessor of an active even state. -/
def SquareShape (n : ℕ) : Prop := ∃ t : ℕ, n=t^2 ∨ n=2*t^2

private theorem odd_sigma_square {m : ℕ} (hm : Odd m) (hs : Odd (m.divisors.sum id)) :
    IsSquare m := by
  have nz : m ≠ 0 := by obtain ⟨s,hs⟩ := hm; omega
  have eqn := Nat.ModEq.sum (n:=2) (s:=m.divisors) (f:=id) (g:=fun _ => 1) (by
    intro d hd
    have := hm.of_dvd_nat (Nat.mem_divisors.mp hd).1
    simpa [Nat.ModEq, Nat.odd_iff] using this)
  simp only [sum_const,smul_eq_mul,mul_one] at eqn
  change m.divisors.sum id % 2 = m.divisors.card % 2 at eqn
  have cardodd : Odd m.divisors.card := Nat.odd_iff.mpr (eqn ▸ Nat.odd_iff.mp hs)
  rw [Nat.card_divisors nz] at cardodd
  refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2), ?_⟩
  rw [← Finset.prod_mul_distrib]
  refine (Nat.prod_primeFactors_pow_factorization nz).trans ?_
  apply Finset.prod_congr rfl
  intro p hp
  have h := cardodd.of_dvd_nat (Finset.dvd_prod_of_mem (fun i => m.factorization i + 1) hp)
  rw [Nat.odd_iff] at h
  rw [← pow_add]
  congr 1
  omega

theorem square_of_even_successor {x : ℕ} (ha : 0 < step x) (he : Even (step x)) :
    SquareShape x := by
  have nz : x ≠ 0 := by rintro rfl; simp [step] at ha
  obtain ⟨v,m,hm,hx⟩ := Nat.exists_eq_two_pow_mul_odd nz
  have hc : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro h; exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr h))
  have hp : Odd ((2*x).divisors.sum id) := by
    simp only [step,nz,↓reduceIte] at ha he
    rw [Nat.even_iff] at he
    apply Nat.odd_iff.mpr; omega
  change Odd (∑ d ∈ (2*x).divisors, d) at hp
  rw [show 2*x=2^(v+1)*m by rw [hx]; ring, (hc.pow_left _).sum_divisors_mul] at hp
  obtain ⟨r,hr⟩ := odd_sigma_square hm (hp.of_dvd_nat (dvd_mul_left _ _))
  use 2^(v/2)*r
  by_cases h : v=2*(v/2)
  · left; calc
      x = (2^(v/2))^2*(r*r) := by rw [← pow_mul,hx,hr]; congr 2; omega
      _ = _ := by ring
  · right; calc
      x = 2^(v/2*2+1)*(r*r) := by rw [hx,hr]; congr 2; omega
      _ = _ := by rw [pow_succ,pow_mul]; ring

private theorem earlier_active {x b j : ℕ} (h : 2 < step^[b] x) (hj : j ≤ b) :
    2 < step^[j] x := by
  by_contra! stop
  have := terminal_iterates stop (b-j)
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel hj] at this
  omega

/-- Every pair of consecutive states contains a square or twice a square
whenever the orbit is still active four steps from the first state. -/
theorem square_in_two {x : ℕ} (h : 2 < step^[4] x) :
    SquareShape x ∨ SquareShape (step x) := by
  have E {y : ℕ} (hy : ResetStarter y) : Even y := by
    obtain ⟨k,m,_,hk⟩ := hy.2.1
    rw [hk,pow_succ]; exact even_iff_two_dvd.mpr (by use 2^(2*k)*m; ring)
  have h1 := earlier_active h (j:=1) (by decide)
  have h2 := earlier_active h (j:=2) (by decide)
  change 2 < step x at h1
  change 2 < step (step x) at h2
  rcases reset_in_two (x:=step x) (by exact h) with e | e
  · exact Or.inl (square_of_even_successor (by omega) (E e))
  · exact Or.inr (square_of_even_successor (by omega) (E e))


end FirstStarterOrbit

namespace A394543FactorBounds

/-- Each leaf contributes its index unless it already shares a divisor with the base. -/
def segment (base lo : Nat) : Nat → Nat
  | 0 => if Nat.gcd lo base = 1 then lo else 1
  | k+1 => segment base lo k * segment base (lo+2^k) k

theorem prime_dvd_segment {p base : Nat} (hp : p.Prime) (hc : Nat.gcd p base = 1)
    (lo k : Nat) (hlo : lo ≤ p) (hhi : p < lo+2^k) : p ∣ segment base lo k := by
  induction k generalizing lo with
  | zero =>
    simp only [pow_zero] at hhi
    have := show lo = p by omega
    subst lo
    simp [segment,hc]
  | succ k ih =>
    rw [segment]
    rw [pow_succ] at hhi
    by_cases h : p < lo+2^k
    · exact dvd_mul_of_dvd_left (ih lo hlo h) _
    · exact dvd_mul_of_dvd_right (ih _ (by omega) (by omega)) _

def coverage (base L P : Nat) : Prop := ∀ p, p.Prime → p ≤ L → p ∣ P

theorem cover_segment (base k : Nat) : coverage base (2^k) (base*segment base 1 k) := by
  intro p hp h
  by_cases hc : Nat.gcd p base = 1
  · exact dvd_mul_of_dvd_right (prime_dvd_segment hp hc 1 k (by have := hp.two_le; omega) (by omega)) _
  · have hcop : Nat.Coprime p base ↔ ¬ p ∣ base := hp.coprime_iff_not_dvd
    have hd : p ∣ base := by
      by_contra hn; exact hc ((hcop.mpr hn).gcd_eq_one)
    exact dvd_mul_of_dvd_left hd _

theorem minFac_from_gcd {n L P base : Nat} (hn : 2 ≤ n) (bound : n ≤ L^2)
    (cover : coverage base L P) :
    n.minFac = if n.gcd P = 1 then n else (n.gcd P).minFac := by
  by_cases hprime : n.Prime
  · rw [hprime.minFac_eq]
    by_cases h : n.gcd P = 1
    · simp [h]
    · have hd : n ∣ P := by
        by_contra hn; exact h ((hprime.coprime_iff_not_dvd.mpr hn).gcd_eq_one)
      simp [Nat.gcd_eq_left hd,hprime.minFac_eq,show n≠1 by omega]
  · have hp := Nat.minFac_prime (show n≠1 by omega)
    have sq := Nat.minFac_sq_le_self (by omega : 0<n) hprime
    have hle : n.minFac ≤ L := by nlinarith
    have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (cover _ hp hle)
    have hg : n.gcd P ≠ 1 := by intro h; rw [h] at hd; exact hp.not_dvd_one hd
    rw [if_neg hg]
    apply Nat.le_antisymm
    · exact Nat.minFac_le_of_dvd (Nat.minFac_prime hg).two_le ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _))
    · exact Nat.minFac_le_of_dvd hp.two_le hd

end A394543FactorBounds

namespace A394543FactorBounds
def base : Nat := 0x30bb7d6571623a6ec67d3b83dd8a82acb8d9d0863a44fdc51e06514c19202315c06398b4f039049a3e2da4be9e1999fe6bd2e8af20e5d9195e3591ddfaaacdf42bf729fc69eba6e
def p9 : Nat := 0x613a0497aa700632594668d2175f6874157ab081f7d649a3e936c6608f20575cb03949974ef1fb62db814d5fdf2c0d0e2d0abb2b26e8cc08403e32336e4bf96f1ffa1b71d1f4c342dc3812e17d7035b9e93905bff2c1a6de
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem e9 : base * segment base 1 9 = p9 := by decide +kernel
theorem c9 : coverage base 512 p9 := e9 ▸ cover_segment base 9
def p12 : Nat := 0x4fe43c99ab1d4b82fb62181608cdf254da35e2509ca1ed2c61a2bc632b4ab01e7665bdc31494e92728925dd7211e8f94b33cf972e2da39b982cb3198b48b74f444d48c40a4286b87bea0b342dd5b00cfd3fe713196fe1a8ef91bfdb256567e83d0f5e4ef8f6f9ff93a21acff3cb617353bc083f1ab635e8507d26ee4308e43ea5d24dde0b1c0b54c1ae384925f2bc1b4283dd5a1d6818e43ed2055fb92d7615f7aeeeb20453336aede273f9dbc43147355bed9561b3167d47f61365a5992721e1c3cd5e6b1b79446b05bc870771d736d4107df5b51059b9a3bff8319130832b54f6820037de9ea7b9cf653b6d1c0d9a37e82d299f2b2116364710c914889f6c5c434731116567cef6d762085c1ce7e7f208db9f843b93d4478594a76af1793d223c27d0702cd452d627568648bad61b1ef7ec587d8ee97c3ad83eef04dd264c0ea1dad1adea22ae802a68734da7e4a1312de6e133630b46620919769a561060cc0caedfd396a9ade2550c1603d29840d68d64c2926fe0d7d245f1819f8ec09ed98e718eb0c68415bd6dbcceb2ae3a354611db9601f72512100a679c9baadc7e2ef50684dae00f67df611174a37f0e0d4ab9828a78c8e5d7a07fd94fd92813231964f0475240b9a774bf08d679d0ff0f27ba0923366a8e3d56f04134f2f87b6acb0e79f4806136de2f7443a0a3d2f3a4716ec861f62dcfc63f58a181987d26ec1c05015a9223b822688cd18e8934197b55f94bd3fbbf956d93c74cb54193fa4235492be0371bac7c60c03b2d3ab16fac739a8b664739ac4334684779568f7ba8358664e5012ef9447d20db63182edebe75ec48aa62444146a198b25836d74d954225debb8bde3fd1fc702db92d856c497cf39a316cdb72d61f205a8eeffbbf4e1c08e4fdc500a6931ff93603bdb5302749b6faa6674a337c963c027a1af07146ea2a7db8fb555d5fc9a6c63def4697757c11e623c79733d1a9e1ed585af2fe3667580230c2bfdb9bb81938dbf0a7cbf93ef619c08baa76
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem e12 : base * segment base 1 12 = p12 := by decide +kernel
theorem c12 : coverage base 4096 p12 := e12 ▸ cover_segment base 12
def p15 : Nat := 0x1faae6e01efe0b5db3cc4b9687dec9788d4bec0cf8b17a92fa6f5e14d83ab9ac1bce395366c9c53c3df543748f8d1a35039880d99ba442201271110b86335e6e3f4e76b66b0d922472b9503698c98f83e7e2af8958198487d48492064139cebb7f3d1667625b316735735d64801be1bff690857cedd84456126ecfbfe03b24ea4f955d5729625f131d510a7dbc7660de623bf412fff95cbc5efdebf14792313d686ec46b41c2e04f1e6f5cdeb18150da96fd8b7a0ea7abaf3193abf5ccce395faa8b07772d81cbf6fa93c05ddf33df2bb4e59531471e44113e021a7cf6be4bba1e3266469a094e7a220fe6730115567025f6e8655d5712c2009c9372808f314c4aae4429e579a9e64c8e9f0efe93652afdda87c108ed637d9562474f0e11cebe61744875b6f43993732f9e0c46631bff044e477c8779bbaa372c9069f5de087cfd15436484cffa3041497a413b41489596fb26377ffed5c6818ec6958cd2c2f66c043632cdfe5390b1c6b85a7802b2e724e8cac69295f6872797f673a49f88c06e0f5506468f344bd20ac048b7d4663ca1135a3a3716f9226bcdc75c13bdb34d022e2b240de9a2b9239092ef15061aa5ac59609aaec8bc7ee2a5c61bb143321fa41f6c50dd2d36f356e74915fe0c06340ffcf1a5ad85ee640652b75f2b3df6327ac4bbc832dba200e7ba9c1978ea7cf03eb9a607263cb39b5dcbe1c04a33b6c5dad84fe67f7d89be123e578133dbf23708b8fd1a88a4f0e746f254fa0164e95175e87639ff41af63a6698009211d25a80c429b9ed4ba8d5eca11a3ed6fe3aef6dfb467134be49927754f99e5ba10dc25bb243167fee6f3d0db0155a1efcdbd24a6194d275ec155e6fcca80f98a85b046e79b98dee5da7551133651b352587f7161ff94949f5feabca590c29884892d8a9bfb66694ef40a3e26c10a75e9fdcb95f6d93029cd042a9e20b060eb8d1863dfd766d0a0a415a66c8e7c79dff538ad5bb696e9ee69b4895c4683acb7dcfa465e475f312e727c13463a7af10a1be93be9cb0cb1b0ef12563e4585b2b2d81a606776d8a241385e209eeb713d627aad50510c95c88aefb26e33bbad518b4e768f3e2b2e5828d9016ba689ca724d307d96e76c09237b82e19c1b87839fc64a58a36ba601f69b10947fb7081e47b01351f9f27f30d82c447ba2be3ea2242d422cdc6a18dd4a6c06c96b384f8ce329f07a0e7bbefb955d7c4f2be5facb2081012956d96416948b11bb68429088caa7521e75df0ac1fa9f7e80e778f9ebca4581bac825eeee368b0e495f81ec678fbd4b844798569a7582d181ba919315b8214a9bb5156b3fe169d98b667e0801c2bcebeae2045e8c8e7701ab528929a3f9dff1e58395b3cd2a4765dc7a63a40513b6fa2464328cbfee8078df776b6bb2d98751fc6b8ae08af528b894312efb5fc2c429cfc2cc11e5f57df9ec988e65d661f153d8d0c614283dbcee4ac869dc63f48f7866908a03ad2b868b13cb4ff4f1fc1768985008ac129bee42d255f31465e9a084f6475bc3f10f04632d977ab5bc3b143330ffa030693d52b01bbd69076270ef5684effd39746b04946bd8b42c5e487e527b5212f8ece4aee26030b269fd5504bdceb7383d73c374601544004866f596ddde2340a877bbed9690097dddcd79324330418ecda49c4f8ab9d43ee1bb712186d084490feb60b5b4ecd9efeb76aca2262d6f64e4f45f6ddee3a6753f16a3bd5f0a6b9ca0b55fb4b7de5168104312a3d99b1139d23e40fd9592765ce3255e32a943fb4daae979119c0397a1ae45056b8ecb1cba325ed08a8175dd4305c0750cf535418ff0ae06374bb25fd21876b28b2c0baf53fa7fdc8ac699e5a1d60d7923a151f1a783fd854a9a606d7d27a14ddd563615e5c758a54ca489e52cd6ba9e0adffb0f0829882053633e72eda2fbf05d83d495fcd89a186b6c1c24ab0e9efd6415235d425d1bcddbd6aabb653bc2ac4ad03a1c8464f8c077474b299d9f9c91866cd3ad0024e628d7a5cbcc0ed89c38aeba6647ab20b0e0d12a066cd3cfbb5a4b9d923f072293ad0b1e1ebf14c2ce8bcc52d12c399e1ccbc515c0bcb219fda05ecd56fe844b056cc0bb2a95c45e3ea9eac942918b7d8e8f9b1ead66a323afc9eba847384b726b31f0befe1a0c837c54f012881df771c9feb4b16612194d7516618bca3eed82101c50d53a76871c0cfdf62abfa160aaf8293a4bf5edf3801161b9964947c531e3d85f145b295a4f606b9bb48d9f6f80fd3d65f1b723f7fffb3568640ae7d1084697d2c6e75501f85b20ceb35570b18eba435a816c3971527b5547cc96388f17e887d3eb059fb1b48896f61af0a5517cd29feccc540713a794d2d74b2aa2dda103d37c19c495c762f142b8634b03560c0e8e306863447eee6215115b76e3e0286d22c1de373fc2b5ed352c89d26c7453eecdbfe1e6efbe0b582246a4bb33cd53bebc040e2cdb4f5faa2982fd915e766e1285c57eb236fb0703849367cf9dd82f578ec5e7c6cb44b30582fd1f7ed6ec1bfd2e113cf2e6a21db7258c577262bf2cb82e4d4defa72f33084115c8da6ae5424ea39e4797c6e6faf2ba5c74e5037d2e97fcf8040c07dac37e112c245b52b38e886b583d652d8a5dc348a798c31b8d5ca20042adfb9a37101dd8c1a482d090046defe2330ffa08d8987e1bb29604641d6eabd1410713b72f0a3ba74edc781d81481d26a4d932687d933aa425f7c9c11009f720a578eeab596a0eec3f28e14eb462e02f288d1d2cc1510703cce0b7b4c287f1a50a873b7fa55ee3e0a3f93673e7e7323b888a82a5d144929a4051537d5f8ed2dda49972c3f6cc989259c98f6bc840f33c73bee5e445d910641e92b20288d13e10af4f8772bf09cb651041a8a81acd69ab9a50fecb299652987d04f1a55bdc0796876aa1bb57e60571d0568d999d8f39b669a95df109a8910c1d00ace7797e3dcf6d0891464f8fbbd50440308ee209ae4c1bf8863e835648d71f6bfb68ff8626b5a0a40a826e6cf7d3586a33a0f7960722db9907796a68663702ec9c9d3e10f592a38b587b2945af70055c3da8795e3fdab905587788a90254fbbe0d5e868e77c8ae8f088bbcae8c00321a3b8ea7fb89f4a8ed30c691583bdf580bd59588f1439f8e0cf095cb8783ccebadf27fdab6c881cdf047ed2571fa1ea2b809388a0a87628762a5f34d05e631ca07c3180249259287953623e44f525aa2c461d9ebd4488191b2a0d1a104100127017e066fd1ecb37609f31baa64d384eb2451ea8300440ae4219d4bcd444df426a4b518edbddc6d0ec27383b0198b278b364cadfbcea58217b67f58af9ef31cd97ec646ef260e2610f8e588d6d1df8b2a3a62695726c937fb2053e9703e7317faecabb4872c43acf40919c3230d03732b674a8c0c840c1de8b23808618973d48523356327b07dda726dbe397de23958e6d0b0ce113bc248fdd73e61f627e7d8c79cce6dd3a4effb9f663b7ca9f136e32c8c97ec450910dd2bc0ee62df4f1426846c01e344b4e977739c47256f373d4d04c3fb4b481f7a8f21490a5d19bf7055447868bfe39492bb4f24383a661107a8ecba7e1ff7483c58118b3c09d3863ea8b182c546a2bf6dd4efc93b40d134c5c417309d80447c591898b0545e848ac5959c25de71b4906092a50c7e574b7853b6be685325d360ca1c9ff41b473ad664e166156fa51595212fe29eeb6ec8da3d1a3311b82e499a140838d78d560554e10ade98ea430d87dd3a15a7a1a79ebb95998baa64a6475b4e83a9598102be416ac1eb7ac50a18f13019106836b53c4540e744a6f9916e74d54899df639bf298b97874ad39e2f63a1acf838ee4f4bb293a2adeb9eb669998b73c6a06bd11413c1b9acc7fbd83e36ce3db6101948cb6eb2833a1a757b560c80417ef0f7037e140b05a765034128444d463cae8155b3a4920e4f3ea1e167f3cbe4751ac99a3c8af0a6124faeacd69fee0ff1e5f076a5f4e3408b25ee17d557e15972436684d0ca02f7805fa89e718b3f3068907b98246d667cd6e2d9e94272eff96ac1a374eef5b9bd4cd7df1c08798a0b1b481189ae4a7aeaa51a5d0cb2a48ff2f9a1d908c8535985432ea9b47477ec77bc471813d55c044c0c0b38ba3bbab98775810a2ab92b34c07f163bde33deda59e8cca18e24940430e2c1c4fc922eb9fcb36e3ba14e97f314d05d1b473f3a0a426b23b078213b7b92f2fb2def38d10dee1548cabf74f844bf39071057461b899e414861b6543ff64e79baa0873be535d5189699fc30cf93ea8e930949040e143ac3fa8c31ddfcabcdf213f11be004d3474a387200729e700149bca49ddff68d86eb3a04ba9fad80181d1da404e8e303a1b3ab94403019983de601fdca4caac4e8951e71ce4e300011fdbab8e665f57dd0e34d7c9b94ae4a9c3f582236a723a484dcb6654fe42c313b8f83d229f6b753c04fb479b8c40cbb72364a88dc77f35b0618819077ce8d8ee91a11171d2a7c79b2b890ba0e2ebba1794f8d611e5e19e1dfeb1ea210ff07970bf4752fc675f164dca5a0cd8f73c3a142f5dbbc5d10db536445a75a48635d5e3c88e108a65096b4b63595a390e64e4a751c207c5504bc152d4ac487c9f2c33d7b32f97d013cde7203bc1bbccb4d13d17b28386be312145453dfdc656749946098e792748e2e24c4141f0affb825c468deb628a3d0d147ba9815060b5cf7bdb8f73cd7eca47dac17cccbd6d2641bbb96411dcd0a1667f10c84f0a54e84e49901756ecccaebf92ae25f521e0ff3852e2f04316fc7e5eff19e6b21967d9e398f545c41dd99dc5cfc5feb071d1bc15cc3e13758399a678a9bd9a3c1842a63141a189956f6c3b05fcae67508a1c1a758f99a533e62d8a491673eb401727e59cf6c9b1d91899df877c8acd464e011a0bf6d179943506675369c3ac51974e60bfe10a4388f8efb91e369a34e2a6dd8ceab15596c25ee27615e1cb5c76186a4a0c42c15b61e6a4ed0bb7476696caa0ae74d0dc5406325210505ec6be0ead14955c6da9668c468cf33dec180994f85a882f5a60debd332d8f1462b2196a0bcab01d16835ec4cc72ba3d0a01b76eb9ce7ad11ac4f621e256f187cc9c8493410ff05cc7f613206cd850d09683ff11ccff8fdb5a9d0450b1a8123d920fa7e14fd502445818d16e33d3e952f35c1d3e086f44e7275e9792f55ce998438be72ee12b7fba18e0679d3016a186bf1e763904d8fd0dac53a2d0da5d2e2a6c78c11c648761a4a9fef275b5635436488c9c19c9686db8dfd9b6598db70ab166d4f46e6fd5ebce04b98e0b85b72bba49be8b237897a02983a29965c205dc6888bba6b8f3b4996c656bcb1911d0f50d4660e29fec07ff92d9c4a98ac74902842153156d9022c73c4989e64b69e351a879d03d2b2de5dc3612b8d3261d11859efd7e8828627546cef8588f87c842ead73f3144dfbba906b572d6954df2b1880eaa62698c80a3ac25427fbde8c69dbd5c8a02047e532c35eced4e79e06d041b384b6263afdd1433c03635c66632699b03b9d7972b8d4ce150795b18610d8b2bb9ee1f57d7cacd14616fe9c5b367873c56c1ca6d9c8d7c3bdabc2988f0f1416c86d8213ddc71baac36cc3f0186fba8248e5767420c50f606bfd4a0944f1670e14b6c78afc26084430d6e2c2ee8d0ca2e2c6391df07660dd45e5d5cd3d05be7fc4daca602eecbb2f9d1d5bfa5240f38a0c18b1dca8dc35bc7233e0c048ea059ebf12ce51628cf8aca6e0fff91644793ef5d112f3c70a579f404e3424c07d5d4d86acf60abb414559beddc5dbacaad52dfed37cbb7135c977bc9091afaadd7eec60d7c45bf4c1b145022c9725499545da5b628fefd5d91efc86e550c927df651d4359dc50a97b63510e142da7e206f8c690fcbc5a0d57ecf1bc0ea77becb2d53dd9ccc91305098c1a098cbf832d8d9ed5b48a91ad89be1d3e2bbfde1db5fcb741119b5d390e6c76d74d31bf963a5a99698a12a401838cb7204fec80de1a8fc5acceacdbd185eafa068a74401ea3f758fe5e54e2648f6865bd7ff76649f13fedb853421ce85ab0a301d712badc0374de225829f05e62b15b2062144d8f8820e4cc2705429e0a5148430e1859bec30ae34db77afb8f2e973030b9c9f2f5318cdb692409a06203cc3d1cc375ce4ba0452265168c67b369ef7778b8b8c2bfe9a4db29fe7bb6a74fdcbc31fa32210c6def77cfc7be5584890dedb42d6faf2c54746654bef0f5e046618cb64f95237522b15ccf79919c6afe89623bf7cb214c0e33a51a98ab6a294af0df8c01732b542b4703ce6b2da3f13e03ef15106f2ae3afa7138f11aa66b171eafde6742749e4ce2041e1e7df050f1c40b59570a93a8c8036f0ca1c00f511a299e307e9cea8aa6443ff3c7d86a324ad413b35540bbe0e37bc72acb70e4598d51b4d6eba2263874530a1fa4ffdbfd76548a928baa3fc57eedf065a65af107f1db4a6145406e1ba501af3f6c33a3bb88419c68ccbd0e8f01e8cb8e810e35dca774f33547e49472b9648d38f28e52d1d669b0fd89b167a15a3de61b03d3018b0e21ad9bffd069a028445541cd3c05b765d438a095578fd94ae9e91eaa6145b25ca1ba2328a15abc945df85557bef9147d00f2c9af55bdeafd06419cfd87b5e00d1b7ef6dd59926a5692ba7908f9a5dda615005d32046134a23b96d01ee6680618c98551c0323a48f64e7714850a707974c46d1de074e59a5ee424652b7ded91b4c0574fc278baf1ea03d4051369c57f3b7f3061cfa2fb4ca26090fa6033f61f8b8357093993ecc9b655b00a9139a3a11f558df786e13b38a665bf700234e7dfec95591fddc3b012f2a6c950d32e6d8008b52ffc2e59192523c573d6270a75fa0edb0ace53a463539ee7db6140a55137fedbfc429f83d745102ea22ee8be7a272c406524744e3a7eac1ecbaaded92d41fac331324e3992af318f5f1bd6097d3c73cd52181290f58d7134256e4587ae2c3e2c8a24fd2bd64a432432d8505ecfe21496aaa38e7f63667d80a20fd96ef20306e2d708214152f8e51b4dfad8555ce938c258b9472f4d5829654a6ec870ab84ea784494ddf24b34e2194caba32b418c3472062ca1de0e6a451237623896020a2a70df87a1ecf5c96bbadf3d5431ae953a116da53733732d48b2a7229ceb1d36141d91da86c0825e13e5935d51c75428b2f3a78d9cad329d574139653580724385a1842484408bbef823cbe4b318a90bde071dd5825568d5cc56b22b935e28114a474332dbce08de406daae238d5b2a64c86d43b9c1df097dfd95074f9dc1687902247d4d7188c4f27cfe11f3589cce5928eb8063441798e1f338432c78af7db8106cee9c91262e7ee2890a1f61259b7157ca590e02d8ea00f5c9bac9ecb95180467afc6497afb65b04709783e13704b21f22a94bbc68e4cb1047ab7d4b94ab0a526a9a9564d7225137fd029f1096a7a1373014d5a40a9303f93ec7f2f32f077603f03b3851975f1fe3c325262b2140b424fc087b665e3e91bea0be245bf7901c8e25a90f70700c579a96471e27ecdfc9f69b6983b03f358bf46c5d1090414a0bd8021553a263b13cda7ac4fc069c34570ab2256c1d45de6b79272cd1f4ed4ea503a004e866c5902f1791ffc79f08fab1743e93c4485c01d3ad3c51172e8ce9aa3c92968109784bfcdc4207330c9f46f331c32e311801f4cdb3cfdadd93b327ea433ccfd01fbbfb835205414c3cdc5349e51369218d0f2590c33dce79d698f93d738e10e1804720b23312a20b41fa97dee758c47d74462f0f9f3fab0bbdd1e3baf847e0008e8061b867b6209a32b8ab4ca401500cf96e270dce46a43616c34e372a1ffad9ebaccb0e954100156ec0bf2092b0ccde83ae3ed3ea7cd526cb03e33f437d691a774ed43ce3ed07cd514a0a85544a068e4b9235633f304401b1e83b86cb32a45d901f2b9c1a2d5fd63f521c31261677589ba72256164ad6aaf334a14c5dcca7907fc950b2375aff84ce1da033cbe1e02b5e90863c99e8b3e103258efff1184ca87cf95390d0397c16a16fee7cf6572b887cfba6f333387cb445c86bc06ee188a9a641dc2d15f92c17a1f6422d9325e94baa3576ced8f2ac2ae71ff280564fab2699f27316241f1dd251bc922b07320b1a50f635c82901a6b89b7745e3dfcacbc332e44c1fe16089833bfd43bc11aa6d00602088a9cf3769ae642f3f2af33a0695f777078635f0a74737c26cacd3a08f61cba15ba0c1a8cb224de28f66246de82e03f93d0e1738afe4257b0c21666b9c4d1b6
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem e15 : base * segment base 1 15 = p15 := by decide +kernel
theorem c15 : coverage base 32768 p15 := e15 ▸ cover_segment base 15
def p17 : Nat := 0x72bd7ff9ae3934998eabdd35f951ef7b88b172eab5377d4b59453af6ccc25ab26ce5a53e51d6a350619fbd00be5afafeb915436b4e81ff211cccdf37dcd14762d4f3e467336ea3faf99a9119527abf62c5b06a541351bfcd6f528a1039e78516b2046a145ba1cf42e49aa8072ae0147adb8884adcd583c51e15938257eacefd5813c09316750037caa14db3499eaaf9549fc2c5138e9f5abe6d9b661013989a843bd4d407bd855361a336b43e06dbc53cde475f9a71d547981e9de3617e791ca234c9c06fa2e4bc64fcc8b56af3a09282ef7041c97597f2a5fd48d36e3c98efbaec7fba7c5921e468e241b1dbc87908f9b1e0d67a08ea44fdffb0d18eacbcec0e7e8c399f15fb59d20b7eaa6e97757c87b8db18307a3f201c17dce0f3fda3d46b65f095ba0f11b4e0ea1615bc01a422a8055be1fef22b1bef2273f1e5dc0e1691feb2037ae825a0f1c4a247d7261ef8eca68acfb8c139dbacbdf96deca286774e0101b47e2314d4e830471a056f09151852ac64debed806895228474054f5bc7ad67675668e142231ec9636da572ab6834be22472c211be295b083889109010178e4f652bbfabac79a739c6b33400db8edbc3931df7f31782b52008ebf17db332f1ae2b673d9237f620d4b250c80f470ba188c81f3e85f87105321341581584f170bcb5c087bf4f4f81be6757bf145c59f9c4181c60d8b58ca43edfe90181762b3ad6ed0d3e4350526656bc77464434b885cc2e840a562d139c5bf147820d47df2340cf0aa3c296d581c4d34bd5857e4071dfe5f035e933960392c55eb41a2ce8471b38d5fb1ea42e98b6c0f93e950b6b8adc26b1cbfe50d8ab75b51263fada4cff9c9fe9e79186fb6f9cc2f3816d3730734032cbf03ff33fdb93ca6e3ef159a0a73c9be48f10ab26f68eaaa84d458def9033bfadd9809b960d2afe802241b70ee8017176a0fba6cb2ad823a3e726dc22e1ae7214a3d4fb7dbe7e8ba20fd17d0c32efa17d67f5247e9e8d4b60c6a1d9edcbc224386b2b74fe99f4d2d040870786afa059890521cdd663aa41a1f9976e76fe7bfa72edd9d7df7510fe3ae56c56526416bc6f850afb72b7c612a54f30d9d8bb5b9c29090234f0a11874465df1a18fb30bf9152840ad91131ed45d2b89664b13a7a88650d3b2e3f711c05694e9cbe50a271eb7c2dae0b2eabfe9aa5bd8c0533e35dd37759a279ecfa4f46fbff75d92f64fe0ec68bcbabc1bac0e778ff6baad2a1aee2e1dc8c017e3b27a18dcd9744cd5baa6d8a8525aaa7eaae93e2726ddd837678a72df8b80b85d9dc824037ce5045b454fc44599ed456c26d4b08e39060fed8850c4221784156ffc8aa0b4c5f08912dcf27e6e8466c38a2b2410b2d4e9b21e6d906a989b15275eaf5704f5eb3fa2fa4aa3c6cff4c79cefdaea670dc7ceb071e8e45587901f40f2967add77651f56a6194a4c39676dab7ede865a8181bfe1ae386080d7e5ec5cdaf8b4de89ebd5b756ed08f6a08959c712d021f5219ebecc552487054b47960b636f9a53022def79d0888a97e9e64fd695460ac9611159b83e5ed2c9a0a46a77c2dcde8b0741f1cf88c95fece168ad134c5494fc4a5ce70886be5b154da633aa149e03839628f9242faebe7811ee5eb9568fb04a8c3e43c9768677866433f4c8524c8909dacf88eccc2fc164d82c22a7ab4c638349a0d1484e38098a5393f98658df0edbc4224df59c9d4ae74129bca6725fcec899c752d93acde1ff1e3a512afb80df42759794644ff1c406403c56c5d00aa3f5f0b3c01d3c2ce488a985f2b31c3a43a94be20f2640ab7a58b14ea9edbcf0e4bf9ec1a3977b44fd2684a07c7b2dc7f32469aabb5ab4a4bcb0828d87d46846bf43bd3996ca6a9282e23df5b0fd4d6c9057b25af8aa54103cd0d1216ead58b0ecab99ca86df43345301b70ed660c4a00c0aff078c78bd1e70006b9e869e62e1492733abbeb070e0397eb80e69ee69bec5f7ba60bff388168070f8294f550ac5bd0067e4efd728e62f75d6b0ddbe3b89fd96ea4ecdbdc0b97287d143caca1186fbe39f6bf04dc5480588f90d4716fa845e6846dea304f96539d9f6df2459e9a7db03706bcd93075bee9d7cf5a6a3401bf9937cf45989e9974dacdf845adb7b8b8f687a3ecc142baddba280ea7b30f04ea52aafdcbfb96839b69aa6db176cfad2c7e50efab937ce553316a423cb3af752d53a6df986f0eb7434742223014cf195d978c8570ccc4d23c5492bc112901d076b8f56eb9dd0d24ea78ebcb618313d554d96212efe70628d870eb971b86289d5930cf032ab0052b73702f8c72865f2f54ca87ecf8cca0942b28efe96441c0d812f2d522f6e064e7dc01905fb40cd3901cf67d97a64911048d7212ac788d865414384c15d115498ed64110ccfb9ad576625636caf382ff1670b04dcd4c706fcc370b013018d1453f13ba12dd6501aa15930ba3f8ecaaa502f6c55787284bf153ea75f2bd94721a4fe47beca5692cc6b85d9d32a903c5a961500e7e7a6d75107d7fc7c3dba5f2b912a2e84ea8ca430d9ac84aa2176cbdc318fad98dafb0549e9d115536229e3fc3d999ce067560df32716772bbe7c182f32aa45495cc81833e4ded9032db29c2fd1051406b3a4d7a23b36b3b596b0e48316defc81a3866dfe0836bbb30da33318638c44232420a2c29f61926fa32c223553d12d11f9aecb0b6d45b3654a9490e29995994e1e9510fc9524c8ea8436fcd83be74d1ad7734ac299bcb8f817dd6d16aed306fe5183daa468374865b4559c0cfa2308bd8564eb2dcbcb8e1d7bab1d86304aceea708ece2ca8143a2c400df13779fceed7d31c54e37c12a83e2b768f1a3cede34cb011a7e2382e84760000c21dc35ec5e1ff91cb073ae31a187c35b75e4fe73df7edcb6bd8f6b27134e26580080d3f108963c7d2ca16ae5bbcac6516c2ddaff118e977d0f2c3083e1e1c491e00362ba3d936f356738831a227f46c540b6ac910933c92a3482af7b083b9f958a3d9a861996d79fc779c6830e0460acd53ddc250bcff33e7b91668375d6105a12fbb1e0d84df441378117da2d13972e1b779814a2965b46788bb323ea4e67fe0d71a973bdb644aa799b0df83ada12b65e2a02e0af47f47889a456a00952231f70c3cb160720ac42c293280b776d0f25bcda31c48e0ae0f23cd65c34f984d26203049afddc6b7b631a2202ce451a80b5f70ff1aca7e3f210fd9317d5a9d2f42e499115e385b9307725bc91a25ba7ba64951dbc3ae5d6b4891a82e0aa04601427c7138067d9363507520349f4ac4a51fe70faa76d874c9daa098fb297d8847a3bb5c4481fdb690d193b4acc5fd41be72936df11b024e43f30ad3c7e74af2e16cb84f06dcb2f2965d54ee01330fd2593a0851d2c132c502485bf7953f95019fba4a00f0c84b68f36eace0691f660444b9c063b7e7bd78b7184c348ad103968a2ed7665c8024c7fcd5ac9b15ed938edda5c7427aec493425dbe805b8dc7ad3f076b56e09402943a2f8deb934a8984380ebb88405c1b0031ac395a16d5a0097d63a53a9c50815152b1091443b4d6f5034a48c992ce52a858c420626200a5b3b8bee63de234c6206d15cd954266543e0e535d7ecf3712471dd3c58d62a882965bf13739c20b54174433bff79c2fd10997aecf8ffaba771e080d0278ad21159617ff6b275822a2b7c202421c9a874d4ebdbcc1cc9b7f1c1557275f885ae7d1281aca2e57be3a95eb3f6b9b3ba4bb75acf47d9f57fa20bd458f8504ff2ae692a6f8e5ed3ee605c4b603645bead2f5b9cb91fe83849926594e77548b8b92d443adc021e2862ade293d99b8ea27e73a70ee81e7158e71ac31e14511a8e139237a3b2c237de85df56cf52afb691acfeebdbb526337e956b639bb9d07c9e18f0425ab31779d7a5aab67dcc15e16727c5c356d2b3d48ff34a92cd54ceec1a0da3eda14a8d9e44aded968c7892a5ec2284ffe08ed4c8a15e11cdd95e8a7ace741f23672a358fe1b847da3b59a2e10dd1ee517eee3f39b822cec8c013f42db10f09b4b944aca92db0f6b2c14e0c3f25900fbe212d826a77c6c45f99cdd6170f2b87e5b34fac2b09e95754e78a947e82cc1c0cdf7be6fac7cb009701a25e8a9f253c9e43ecf311f403599510a76a7bbc3e9f59ca93c9c27159e18a014020e5a19d27bfb6329a0765d034fc02a40afe102f3c663261c1e0a8d55ac5400d5ce9dd1fdaec34e9ac22d8456cf44bbaaf68dbe3603b936e15434c7c5bbab3d334e6d0c70f901ecc3064b8e0cf22dfa424ef82668c2adfea02b490e7dac1bafccee70d896f46f5e81aeafa3ab8b28cbe06cfd86188445847d5f801bd9ea0582b92d859984686e10bf019af867eb8dca62ccc2592718509bd72c3272d076d088d2770dbc407940adbc3d5530fcf46c965ad69d232e3eae32578034d2c9677ef3fad44cd0d4d890c3c5921847474defb53da98e5b9d77735247f0edc292ab2ecc3bef9ba33ef04c52cbe01c6f7bd9f068c7e191f10e7d833e10a9a22004b8ea0312fbadc981df590a8b8df0cec183143df0f0286e9e45d72f13fa0e4f467b572e4eee2cce99eaf12b583229f3d591f4562e95936ce4b18808e723dab477087c6b624649822966e5edd6abf509a1c326d49111dd178bcfffc2ea5d7320ea0df00c4fd4304899d768146422e8617efbe70d38f3c7b5b1b2dc03d672f391e0f5ec4b72ba0727898360d10e594ceba9ea34eb1f8ba44cf5571764902476df74a8e11857810bf1a27024ff4b9f6c6d226f536ba173de9a7a063a77497830f112998df13a54ed5cd083987ac24e75fd741e9c7c3a407ba8457010a8ec64c2327ba88b7c9495279d15b16d6fc41938519bfa6048d49f1b0439b94e0bd5b67f9e337b3d1465d765c9f3334fcecb5971574a5cc20c855e7406c7220bea317238df6a8690d50017922eff08c8a35f8acc72941466224ef96a16ccd46f8d47b76844cd2d17d933ee41ad190ff6654b2cd3a51ad0198dadd4e7da13cfbb46634d16c3aecce4238c3a8a46742056853d5a2db56bd2735e63d2b67dc64474dc3d3e74b66710e621a0742dee5ed21ce879c76489ffdcc84c8c2724fb3230cab215477643a2995da49f23fd8747c82679196f664b27e4050346028dc98c46e7654f3cffaa23389a5c2c7163476ef459284503a0cd2f8358451534e8aaeea86601b705e90ecae21b72f6159f2016083b1a688ec6799c3d3a0976eda755745279a24341a95c9fdba5c7a224038229d6ae475fb9e5d07bd988aece858dfaab688245f236eaf8256692e145dffcea46d147f1a2521e3beea0652cfc1439643a2206e9daf41df01dd652effad3416ef54d904e9d6cff2354aaab9f11364b7847e0e8e16ad3da63967eca4dd33006779a5cb75ff7580344eacb09cd9d027a53b71284d51474e3c83b2c3065287a87053298d03d7122e93b527de714721d7d0ffca1580c31401083f7f00661d5d0d8cb2df40e6238a039d8f612b13169f7f841f3210c30fe656fe723c67f539bfc2c85395e1ad3c86ae008e9531ea44c048541f3b36979464dcd36c86e90c3d3a5734cb3a7b6832d35d8294628f2725a53e0d4ae0fdbfecf8f082cba8a24356189c43ac8abc24168545580b675828974d0b71e49d164968da9dcdb56a9eadd5d9ed105b1b2269008c77b1b6ace7e8dfc40b032e511724545e58c9d2091e8683cb1c1d922423b18cee871ce20c490ae95e243ece935025c13dd2a6243c001a93445378c5f359fa3bffc3165d661cf8220d6c889b6e34ac5372076191c94f02df8698a6b27c5f43365b685a8f77c95794514dccde558e007bd2ed355990e8c4521f61c2e4b17489ab155a5fac23abb9bdefeff310ad67fda08d31d70db48df3a4f139ae600eaa7e0bb06f78b2205d3b054988163f1d2949553d7a7270a8ba10f83468e4b2eaeffd094301a5be75fbe25fcd7a788913894b915aefd4900067afc09cabfba2f46b1801f9a7c1726bc5d04619ff90a3a7d5fc0cb901ddf6f61c7245b8f40be2ed0309b58cfa7633e3c47a286298b42db20a108faf44770b92986c5ac2fcdcf01bf85f400a632830379e8aa81794b13dded21d6a53435772633f172b1cd4d9a8b147bfb41f99c20aa8945af14d7ac3d39840dc50bcfeb8bcf47ee609406293f626fcf0197bede9695598824a8c73142b97d8c2bcf28933849cbe4a0057529a9b790b00bcde29cad0c48a525224e06e06afe9ec3f35a18f4d605221bb8ba117ba373c72dead7907ecb2ea4ca11ec01feeb4580053dda50fa88843ac63f647ee4d11ece30bc258ee758110591727b482af7889e035dd2beb94623e98dfc955d1f5e9cb91be32fde164cb3ce82a4e2f08cf651cad4237fe0551a5326365f62c9ad0ae3923f9879d938228aad35a0343da758bf3c0fa449796bd8f83b2a4a5db7bc0dacfba70ab5801d7020b9f03eca249f4685f04bfb83fc732ce5da2fc95677759c0545dfaa4e58c2dfcddfb4098e8cdbbc34e245878f7caceaa3ed0967b561406ff8292ab23963f533745040dd5264f5d81a7f6aa8814f1abebd7298967c32f22bee5652f2b4e08337886d62400811e7dd564a3abc2075b18c8df06ab7f63b8e1b5233cfbe5da6fb6b37833913e4cbb8467de1ce41ccb6cb84e816826435954d81e15abe1f86cf750d35beabd0c90c289ae9e503cf445c3ed41d55c62d52a5b095d4221a6a9feb4b77e32d90605d970e9c1ee6842eaf9b44a3219ded604c4b95dfce576aa5281204a12eec16bfabdb53ac8a130e9dc688ff0359fb4b423c6643646f0d496595ea71d5a717b76648cd6d2fce9102344391a7d379bf05ba84f5530015403dccbe3f3189b4bfd92eae696a523e3bef12c83055696c2fb06a1afe71da7bb45eaee5961b2070eb767c4de2a2ec919fb44c0dab0677797b8fdd05537099906c69fdf393595793fbce3d176f092350a1e8914f19801ef8f65187f1620dc4f55417062e10eb5b4192f177db8326d4d31b4b8ca587cd0cc531b11b9388c6ce8e7db2d7198d2834ced80f854a5abafe441379c19f984c99b372d0a20ba1de0f654b9b113e8f266b9eeada03e70b342a13ad5c99c17e359f18c9f68cb796f15a6616c114f6040527518db6f04cbc3938dad1be8053948999e1a2c933b0f26df465b8a4898a6393be9261400f005376e4f756680f6c4223949c96acc17213cf5f267cc5d1b064fca6750f728ad9fb0091d0fb8daf7a677b5972702fa99b5095de355b4f783b6b75b65aee5079bbd34c8c8437aac0298abf3d974ca50362b2c8308b58c5093c0bb45a33b6cf3d38c743f251fe4196bc6ce460503f4dff4218036acee258e58b006eae8b3f5f0f48141b401b68f2eb0cf1a1a295ff923fd14c50d46fb37ba10cf431ca09e72e44f500af66698ef9ea73091619759dc83db52392c521089fb1c09d56ad93774461c7f3aeb3d266fa1d98737e137482ccd50724f1e002df689fcb8dbc2b8b429d57281eda165004a4fd8d6abdb5192aa8e20290cb7f158686116e3c53956e0f0c234fc5a2f8c159b98c12a3335022255e31b0bd4be2ccb7edc0bce522f6d52a355420077b7cfa9d94d8cf8f0156d390f63a156c5de2ee340240b478c0e6fde99ad18e145fad397d526b3605c53227aaf1dd8cb001e360ecd363295677be5b78a4c9693211835804c7d08dfc022c4ac8c4418daa5aa2f0b2bfa22cda66cc4d2a47a590373feeafe1afc3934c97b8daa9d6bbd8d935613ec462e05c1d157dd640dbfb91c19283d11011b92c5df049ef58383d47f4ae1bd1b5f68ca4eeba462cd31bdfc43d5b3507411781b85f9581a4107cfbf4dca0c3aa8a28d64643b443e87c5259a1d78ff84697d88c9cf0b7cde00cb2fdd35a111e77e504e60bd8e1bdb381bab36ad4f030eba871cd9ab54f6d4b622c58ead5d202234cb817f59e8fdd8e7d12f2f7d8fd42acb750e7ff7d135e7ecd8a0ebc038f486acf164984dc61722587c30ac1d3c09c4021b4192dc79d7a3ecc8b708c6e2f275d0b0359421ab0df8171fdf07cf67f01c2a20b38646f522352ac0ef5bdaa4d8f76b3b26a7514319cd3e4a622898c5e1c4d1c99203e087e5fcad3fa8c5f104c8bd67d3b300e3b4328bafd5e713a6ad2724f2a8aa1e32d38c6933fb1fb75654e371531f8744a822de7ec26ebf5fe33ea32a313599cdb5d9c9af97576701810dc990d33bdbd3b97c2a4cc768380eed89782a134bb0d17f6698864a6e7a6b66122ca0eb30555bb439c96f06193026c07e7d6d12f984220cf98bb18ff86848ed6eeefc3f7e752f3d2b0c6f08097e80107b66373da7ed02757b56b33a05d1725a6fe7c4d069fa4eb493b7efdc9312d18c66adbaf5ead713c1e54c2478ff56d6b2dbb87989635e37a5fb5761f79895c3705aca4624d5ff9030086f27ebbfbfae686b917145110c01f2d25bd146c1bdc9b33bd648df39cfabb1204ee26e36fd9fa4d5aaedbf52c29ec56a7cb87b9eeaacff8252346ac2c1537cf4c18c316d744ef7b64a88fa650279ecefa357a68ac13699cf3778e9aaf871f91e74019b3c0dc41c853e35b2eec88ac949071f0dac01bedb8cab6ccb8fb0fd25476ec8752022743529eac1e2d788c0591860069986fc8fee8d6dafbace051bf7e5c031d85810cbc73a2d0f59b3e377f4ee1b004daafc7c47836cc8fe8bed0da173f86809b01610eea92c5711030984b817c212278708ada2badc1689f6ebb8d1dd665afc9742b25b602a733cac14417e769410d1789640dc5260e27b4879d4867ed33b48f6d50a88bb5045319ce3f2c5153854f2027677401f4b5e97fc01ee325227d2bef0ecfed18c02bad2c057bae7a7fa872830cd8cb3645ff50b4549a4f23321b5b8ecc6e0d83e58a684ee8974620c55f5f712f6b4a035eee46679d5503940298aeea120fdb617cda3a26a683b7ab033d064929c3c15f1d35de05fb905243e389ea99b8d3238c1d83d9ca74d267e5072f96bddcf655e1ab1a7e021638cff9c48718926155229a905616b936f8ce008c129b9fa167363906523697c53a520a001be0549650bb1e0ce9eb5e76d222762c4230a6ddbc540af8b280a9c16399fbb20f5568b11a5edec6229a9087b4a7ddb7cb16358e57e91b38e9e20a4e7ecd2cfd800f053a16830315c37b797022e2afdbdcd057664e2240f16fa8df36d3bc452c5195914b6787b5c210023bc8428ea367e00f4014e65ab345fec5825d68e43ca37d1077f9d52266dfffde9130c4435ea18ef2f545da5b20e881e8bf80c552780fd3dc2b7cbab47134fe5f51f3409c1243774703101b93c24ab450d5a4a48a0003bd21009fe0b99f400bfd9a12c17eea745ca970e264c6799a5f9549accf014041d7a19a63a60a9f5a8723313a6a103af10632f7a0ac4cc61ba6408841338bfd8ba9d70f55b926980e4b22d6437f8a4952a93be7b22af7b6d478e6b54ddfc8d123a23d64809b2487fc277103d71f7dd96386d4e47594884e39e0f509c8046cd9e8719a0951cef75342ec469765fd57bab5ace9614f5f68895d7f43d02484b06b7b6f2be632f87d2bec6a17388f487bd609e65f89b39eaa871593aa691e12747d99019e7282c443a2b660fe55653e70a7425239ac74db2a204e39e2fd5d41c30b90c74124f6ff9eabcc1c4693b63cab7e06e27c72af58bc1863c5fed8c15545fc7478985ad9e3007e0c511b1dcb41b9cebb750e346e31d1e57c16f0a340fafc751afbd2ad8521b7a969571d092326597611f70bbbc655cf0f7296972c9f403eca34c7cdd606185681de3c9e0670ec9a25f1932a66a1ed16af9703977b2f11bcfc1a091c731985dab02cf4b3811bb57bb4f4acc6e568660521a64de7224c2c1e2e2fcf075c0cb84fe5fc5ead42bb6e2df3d3cf5e9d05aead9b13dc86746c89e20f314c2558b76b9169cf4823cac2a26292caee99e91fb7825eb00226589ab8074df55adca261aa54d3ab4a9597df4ae0cd8949d4eb4c079413b484eeea420c6c064b512689c1fe3d7f9d194744a9ccef54c0a915e89db9e3e3473f131e34ad62092f80261b555ac9c8506dacaa2f1d11c9528fb41f0ead7cd0a7c4991157da12a826bcfe61a7021b7aa322042d6512d4d897b1b0dfaff4f81ef1b6b550872f575a816baaccb3b8bb2baae137b8cd5e17c58e7dad08f7a12c24a15424505a101618b0bf0ebcd9d8e7f85839366d2e4283b41cb1a0f66967aa2d69da96d820c6e16a8749a10b6295e04040a76ddada927d01b46e4c20ae2736e0cb58bfae210492aec20a77311f71bc58999ad9b28045b79db46f7ee3475db42f91a97cd0a16349c908b8354d5af8f0f4ae29da57c014ec48b7b30e76d1e869b1011dccf9ccdb6ae9dbe1dc258b1a6c10a4eb17dc9191b1e5d66ed66235f2471e63d868227bae064cb00044447819506a4eecaf8a0a66e96236c110ed013e3cc8515da71615ddf971ee9dbf816b9228a88e1a1e07377e85de77475f80228a3e95dcbcef854dac9f718cd9d8d2903c92444a4e97f7a4f92aa6ed8b236cc1dced337803efad850854ca3a776679b6750be44fa663e8d551b59d6a3b8ace0477f04183b3cd6f1cb487c1b7365d2b19efe84f25de35d604b263911bdd656a5c45a2b673462991eaba78383d5738fb310771a04a66a35160af712c870658fd78548623720e19f30484e20fdb187f466c77273c7225eced13fe31658a49110faaaeca9f6ca95dd7efc500baba77a21926966618c7ed0610119891ff6983063d9bacb9e57027cab24da00ac2c72706c651c3e9c5a37cdc7cfa76061ff35c8be73985a0ca70e6e3cb708551c242b1b5417d7abe287769d06695152bcc6e17445a7c9da9a7b0a2e446154007c4662b4e18e36806acfc44f4ca78b1b1f3f2584a95765a2a8d03eb1a1f6a5b236dc86d691d7df4d74d3885c40c0dccd7e9f39ba7d007f998e1355eba6609ba6da78f2ad648fb39d4a08d894d69d7e2ac665786216276af537084554c9ce83d9f1348386e32a1c2b96f6bab45d3cc73781472a5f1ed7a3012fa52b7f43d791eb37d88f94042d3a9a308c5ccbba7ccb796f83c2dfb03ea0a15605027391863515d4876fc5cf57ee381bcb3c7c02bc25c5b0e7cc63d7f0921ca39a46e921cd62c832c6ab6801422267128ebab95bab4daf8f7d4a17e09dcb46606280f49ea73004c4aeca7c50fbb6f4c94fb0c4d862c50a16b76f8fa38f907e07704c913165a1e46afbfacdf09d2d882bd9e162ccad30bd171eaac348038d782d2538eb05f7f62e23d545efda444f816dff4a7054b9ff7f313d087361afa10074cb437a60cd1875f0898b467f9710c54d4749a906633837490243aa8756f1c055aa49a985fa2acad1c5b66d5e342391f0dffdc13653c2b99899d0121c93000052aaba88653db4c2d2efcf58dee4432657136b776f84212d51dd1824cb22be3885afceb8bf79461aa7d2bc2bb1499348bfb06263d01836d9adec99f13adf13456950f4c0a54fae14cab8ba843c627b5d8aa9ff226e7dda4faeecd7d79a7598a5077f9c767542a795ab6d0e7c2ac6d3ada00575549d5d058f6fd91ac522eb7a00a1b9e598abf098ecbade3c0647c0c59b2f1724c66eb23f85d56bf434be796b148494ff7d6fc1994915f58038974ef2f01ad2a95f9050a8bedbee30bb8f0812817c2e4d33971dd8f63139e10cb0aaf262d9339295b4f8312053cb04420bfe8b618edd428ed93c46c4ad7509488a503da240a7e5954475fc0f73023dbd08e6662c98cdf6af958907a28a050641424136a438242a2991d652d8790223ec328f8e0bc83b90ddea004c420798b7accfba1d836bdef63dff1ad0e0b5702b8157afca0d4282e11d95ac72856f3a4844bc73e0f675304a67a4a05fb663880a57deea5bd5e59ec5d7f8882a5437fbdd5bac478c09da507b5ef8c7f35a5af161bcd53a06f28cd11be8178631b69e3b1128a3b1b318eb5bff2c3867411d80316d77fe3bf8181e91e42c21dd0b354906f5787b0988f4a2ccfe088c3dc55e44d34d7c6f5af266bbd44989360a3085fa54fbcb50dd6929267ea6a796930ed24cc7b048fb491805573c9b74409f9fafc5983a8076d643f89668d5a1f3ce0329e2b50fdac99c6f9a5fbc71a5c61068b0f9772fa519b7e8a63281771beff6cb060a73ce4325a084d2ec8292e2c52b5dc2d7ac7f303034cceff49131504c755e8ff6335931ddb0faa986a473b7f6de85d1e4b54d96a94c5d5c15ea22e270574eef506d313414cc65af248e9254c6ba516fd8b3333ea56e188c03082176a29d976d6b700c14bcb9dd7fac72812d7d1252f3aabfffa3ebbd3274ea90ad5602ace4528573e0ed1dd595ee026a16a9930a21c151d1e90cd8af6d2d1075309ae1afbf1587f96d59253281493ba3f884011f511411e05ae7dd563355ac0d03fab33e83e519e8fb07580b9ad652fd705c005ab14803aecdcc8237b3d2648c459b2ddbe2b0266617b4d1eedbe32adf83a6d53f280cf0389170dee33e6d49bb73eab8693935081065162425029c42d520d76f4b93856f0486080af1406aef3c59dd2e41842f4b43e25fba4dfc0d85a0416ab5946856cd305f3645709b9499ae69e29d6e8139af8e2b8b62c74ac6b71a76a1af8206c63d3d2cd59b53a2f46d226f6181ca2f5c3cd36fdc40748132d27139c495a978c0e3f85adc427f8be44a01d60c2b2f82525aedd7e870fa07d69d54e027e23bae984543007493c2399cd148f6aad569a1b6b6a88b009fb9f1c501b69e467171c62ad6dae40b9850158cffdb352e05af1ccd77722a510b37b65a2d859ba4dd46599800dfadc71e146b1eec372621a983701a40041495a411a51b1b6a3f458e51a6c0ad9f5ac2f742ee7256218ea25888e70dca554f8b97dd3724c1abd0528577c362807e5afb9fe73fde0434783fb81ab8f36b30bfd520ff37cb33a71152358be28bac13629c04a42e1bb358d186210f34fdbb8d3301a0289ec259097fbdfdd162990b16d05b5661644ca21af8609efadc6212a8b06764dcd1b016865c3fa5a4b721229402ab09ab64f7d60c583012e32e595a47e267d56258df7f71dfd3c3ad233f07070c94621e93f7c8d438e50a4d50f476a2252dd326c442198799f295b47ce5f0e0fff5d84e891454c111b0f12a7c80087aa7c4b87952fc8822a82cfb693e8ed46400ba4afeb48457f6d54ac7c3c293406764b4f9eb9f2f232cc6a20d543f44ec4ef828bd558dc8903adaae7ee61ef08447b3fe9ddb0e8ea564c4db40bdf076f65ba280fc3dbe2fca034317504f6e378c2ae9cf8cadee3f6dbf746ee18e2a0b73fdc05764e7cc3afc848026481d97032037534861849de39dc8d253f09c52feb6c5eefcd0d4f2fa783c0b6299b01671f111d29305df1f8a689ab7f347adadcff3d183cedb45d573a4c626a486d71e1816b06356182ac87ee7597f74c3cd48addc2b99e82aa6523e2da57c91a86fda26f3316e5a4b25157fbebaa32aafa2382d6fa07bf8067b8b25e9c9113468598930fa3fbc98fa8982c7f8c34cd8d6418b060409ba91feacf4183b1ba6455a1e44940803dcf13aac04c8f95516cbd55d5d048e748a0f9b10bc0989e4ff3db91f8b7cd40217a588c7c90b765a58b1576f7d2a9905f22e92aeab3b20ed4febb71d5e1b46dfd979d7e91f46f8164f54a808a72848129849318436bb38eb9eedca91f900605636a8c1a257b365285f476ef3247148ebfafed486cae6c9e64c486a48e4f756186544091f1f726fb7da9c72342d8167c3ee3752952b897bb9fa183056750523db5035f3b9e707eafae1c4012192f32adbc4736ac3a919b6f385c92d712ba80fb49451e569351690107ab7b9cf66da76873fd1367a9198a29d4bb3287360ba114fb3521c204f55352c3e831fbe101474a0ab8666f70e00c177b210210fc348f224c238ca000ff474780126a3d683ff5b80726085a4b967fe47f62f1cd17de387ebf842518ffe32e180584fb4878eacd3a83c007db52933ce1b04210ba7e60fe4bf0fb23f4651610fda1fd282257e8beeb25c8c2ab852b3413aeb44f93f2b0aef1edaa116afe2d48683b28d01b8ba733de909590f16b613987c2cdb6fa46cd8ede5be6a0997d2a7a275326cf534dbe62b86fa1e5c93c045f5c414ad78684f1fe9f30ffe20d5efc1b760f289df887d59ecb6945286012b326260311623992a3515f2e7176c64bc305c5bfb9d98519d2d4217ec6efaf1a0d1f4d4d795f97178bb0f459704ed264c79cac2be4f1cd271bba5073519c47fe1ebda1acc6a6c9ac7acd035a89ee781bf591c7c1c182b63d4d787422d69514048feb1c445617b9d0ecfa0edd89127b48f32b28d85b0bba94d860416ceae4afbe7fdb27f668a38dbe7177059b8c1b7652a1e550e7b069f7801d8c47929233590f80375e40e77312aa6cd797a72a791cfbf5f1b3b7dddc1f75bc030a018fcd4bb93fca89cb2528de04ea2964377c5f7634f38149e2b626d20ba1e214bb36b27103f4dcb4500775f3ee272b543d3afeb8836884f80a261ae6c719a4955e0305c1103600c74869f01b8fa8ef8f254922513fc61b5c7bd6309e0d7e598ce1348e85457fab4b9b25f0697b24ca3c81d856c9744c5d00c83f2d5150342e28020a28e5ef1a6ce6c7fbdbaea18c0a484cbb587614e5dc7e1eb8123f3027118bcf6a5bf1c9a5c591d238170b47c2a3b77a11e6a81bcaebc42773b68137f1e006a12136d193f14e002add615d67465ad8b28f48797700d21e74af54e1e532e70ff03e9218f1767a1185fea24532cf5fd41388688e35b5e42ce6958d61509b39c96b0c87017aae8db952fbc2d420e39bf662c2ebbd32a3e5a3a7edcfe4759010b3208ec71713a382200588711e5aca1c1b8be57e61aed258e9773873a5955db8aef50d67144d98d722015ebf53ffffda131f45adf91203c2c03f58cffb053325fe72aaabc4cb9a7fd088546d13a97dd1da3e61a41c457035c4867cca95e20931e57853a5c5f4c62ab77443c95d4f34391b2a53afdd2f1a0045aa6a46512780d319442e1664925e4359ecde8f6253187b5bf0bb48e6fc2081d6b2e7bf0e15d27d8af590c0dd9cb51ffcb7ad1d758f49327fb00fa0ef2c1d394047356066d618734323c8adbe18ab415353c0ad3d66e1c78504dbcf6ece380eb774b7a480e79ab5210065f4caaa182f54011ca588c1d01171a895513740a4f56fc35f61f649b75a781bac6ff6d9387cb283c609795bfc7b785ccf31235bea976439231f4479ad0f8b9b99836d35743d7f0cb0547cf8166d968458b4c2df71af85f7e984e31675b679e892ab0f06d86539be40844fb9ab815d256b60be8cdd2f457775fc48c7110bc46d902a85e3068e57a9a027c741cc1a9f520acb9d80617290223670b58e9d76f34e76ced99e9e821c6bd794d3257b05c2a4a56888ee4087d7a15246c52e1a2080ca42fcb288a8afc70873a8880f19949e7530d295a1ef356456f51463465f8ada65a6db164cdc4a68783a2c1151fdebd1c73b3fc6fdb53948e8b5cada0aa734f634945548c63db9c3cd5f3a685e1a5b6f075867a3579555ccd615c312772e28b092869f1dd8620e1b3eb2fb95096bc50181588187228a8f595c41bf4313f1c2f6fadf7a0736bbb6be76ad7053090d650a37ab85799013969b6f4aba91f9b707ce5a4736e100684c6948dc145322467f3732b8e820e82b114caea54c2b13bb68d507f6ebb739e53348e7fd5fbd8a2aca62fde46d71843695dd27da0fa8089d8a6519e36cf34d1f1f9383e57a7b64a400a4b79842c618eab811ca37ae77cd4df3b54cbabf1dfaa1c91a51d43cb16bf4a9ac6585e722201e39ebd23e07099f83defd85c5c8f3cc56baa46895f9d98844f04f945bb7fa215c66954c7f76015fa700f1183916c1feb841e2df901835fbaaa528224f8d8bfbbb79392013ebd214130d3cca11ad44e13bd6ee3dd532058b2d10b7391ebd85540dbac73a19b32f0238411563374d1790db33cac4d6263acb8f08debdd952db743dd95b856b44cccf036fed192b07a93c9ad38256eb60afe11cd333afb5d4d9ddc242019626d9951d03f615dd86fc53a9d04d5f7aa921d6e6100e2ffbee3ae71df37bcbaf673736d1541dfaa55362b77070f93187246bef4244311fef00db6fe91618a47f83216226dfa37c8ba0244a76b6ce9631c31ee99c24a61bcb0702b328fb486296434ce731143ba486a024f0ebf03e7611e5b5f33d9351d3c43ef697192268f6f6fb3189b759b8ee260790412a5a159276235e903ab414653595d518721f84d8dae206ba980404da84aa486bea417f1f8665b2754d238651230d538a3864ba7346743dc84a0d49c934bb4705409db956b06a0202a6c320f92e13298855c10a01e1d415e8bf6dc0f2201fb3aaab455d4f561c203a1b3044c8c7be4b065024a1859c2d9889e52f886f453a0e7804c3d0a879e16813042a25662f97683d2d953884bb70afdeab93b1df40a5b701c968d0ff965b5d979ea8efa446350dd0636101dbaade16d0816994e0cdb2a645705acaf6a01a36ff456c04e6ba6bad3a7abee57ec74493b898c0ad06d5fdfd1f040b9b9a34a8e39fbe89f7b306901defb795b55b0f949c6130fffbfa30a5ddda32e881fe170aef1f91f661ce436cdd59ce099e05336013cd64dcf37aaf5ff7b292445cbcb4a286333fa53c5b1fbec91707730d95eddb44f511794759c80fd4014d67438653c286bdba2fe02a48f3b4db944624fbde6ecb081916f14a9fe2d8aad4955374349aedb8213fc37310254b6aa4a806530ab07d6f341d9379ddd78270b1af400f2fb8ed83769d9162a53a7caeb43a10b16e754925ab03f7e4ce74e5749a6026032d79466df349d52946738f301b024863bcb6e53f4d4742351d2ef48faed676c4a868c8f0ca71930f681668bbfde1013996ef6fe6edf704c9ed53f924a4d5d7d541ab88933d1a86c961883b92db9a0e1eeb5c35afd6a35e08ec3eda1d5581f690ace266f3b0996647973f248bae5a54e3ab53a0267b473a1b6eab71efeebe074b2c086939e388438d286df257842a133e6416924c59c523e52675ca150b087242909619061ad340c8cc2147ee9b335ed82dd31d885fc1a86d89d6aa7162242e256d5ca2624e2b611fe1ef71ced1d2c7b946dbc4da7bb85dd3e886f9780ada3eecce256d8f9a563f09f92042cc4646ad0cc08a00f09b39864db519bfa9f9f339b731d4c4d96a815f8883e0d7833e36dc4969322ef5534584de08d0dad06abc683566028f2891e961a1de1c82bca5a37c27be18447c522ddab5a30d029bed85231c88dca02aa06ab30a227617f67a929e493f01595961fb4faabc6af8d132567819c152411b2b1c665a790f0055afea8efa68620b822d28b5553664d166eee53f27c449ea4b9b4f879e0fa69234ec65cd3c39d62309ebb6fb6615443ed2bfa47039d189a4143c31388f306ab205b5eec5dfd48e2356a1d29eb22964a11783f9b5899136f816c63bf4f0b069979e6d41e8761a0cfe76521398725a0ea233e96e0ec5c874ebdd9143219d715aacbac01111670cfa4c0dc6249e7d6d5288c8ab9c943e627150c6a7ac69981a8ca92a3c9450127918ec098df4d2145fe28e694e79f32f9f89a6679fc344acb9c9f59a7480ebef23a1d3ccdb33b6d5f6db112ac3997ba6b36820ad028fe6413fa0dc5312deae56abd982a6fe3b53903c7f06009c0fdd709e88c824dac6a8dfd6ea81da64a8cd17a7309e669a3d6d54c8e65879f767e3d652a068b405f1d12b390166c009627e15a44dff41f19de879d7f823c132f45f2980b0f1314bf663a06d38911070c44dbb43105a202703c7ef577881f082231884259063392a81ce42c826cc294a85fb9d2a143580d6f50b1c6a4234689d8ffc04296863e0ecac0b77f4c832caeba6377ee6aa27a12e17dab8f326f419a01f6db2815533166d64d40bf684f4b04c5563941bbcddb256c76049510d1c9626719167325f80c9af83a1245f934bd5dd078723aebd609189ee4b5fbb2883a65123c8f06ffa355b446ac36e186beef7e2360e090ab6fed370d5d8ecba1de7ea81d364ab7d9cf415ad76589c3eb0b447f43a320f2df0f8aa75994c21cf61a6991ea4eca399d9284f83e23194ff8e5d3a3b3143673f50108408c4901578e3807e2731452a14a0d640650aba1db398bc40fd1646776cd4631d560a10454f55d066cebf5336239011aa3ca7d4d04661c59856a58f8b12220f9950d0596ca8db4c0ed2bb9f4fca9bce3de7f596ac6c6b3610cfe26be3d807e8b1cedb0f2458c524b09e5407334baf23f2c8eec85b5dd4c2219c10697957d9998f42d5e48db081afddde322031d98f1a60c1ab133c4272eb58ee597ba1b0636f433f30b3130366a311e8fdf26ed24a5857829e2d1ff740d0224ce9a4a09c068ddcc03d2ef9d871f38518a2021e2e4c715f519fde1759b8fa03f83c30add422fdc40890563d7ca4cfb60e681f405eeb39d91019b9c25e23c498bfe474514763a701441f2af9038f22487557843938834f3feb6a23c244c72a97c717dbceb52ef582ae729586f151e251b2f038cc1cd8134d2e5c010a38d751bf8320f217885a72845f50e2f6f808d0d7a80ab00761e6b256850fe8d5fee6c766a40ecf816d94803d31be47cf59de4b3603f2b8a909d8974e830bddb1d2aaaf18c3e94f07cabc128bc0694c7b9d7506080f26f745a37a3bff8aaaa332471dd54bf6936905dd615c28d97f174faa5ef995d61180c62f274b8392bd6a6c4675b05d5181f67071c0d952b1dfe49f0a583bdaf57e057372ee464d585bcf9dfd95c0f2c9c09f364e5b51fec84c33cde2e9c72fa5c8f7403654f6801d352a4d9b8ca04af4e9bdec2cc0c37e135f6834f6ff0a427fc65439224d8fcc68c64471432858dfa11f32683b911c618a349a30baea59bbf10506a7d71bb4e4bccb5b3518d47ba1c1ca9314964deb1d7797d5922da2e45f44cb3ef2fa4060acd5bf80db3ab284b70a3d3192153e06c0a43a8c720dfa2885ddd398434e6d68eb8522f0dfff5816f2c3fc21409a0a56709e3f5244ce9d6da4ca45b4d620f8d6029134f578b37f9a0c2907caafee7a3d7d543f2a29996653337391b9c0f41d8f75d8e048dafd62e02acb958d999f82238a15ab02e3fe1169ca7e94341f06c3a3a56582e778e0ba6d0a5dde53466850241766efd373d33867a1305188d57070c6a6579b7135b26c2a88fc2b4d3695d355550933b67f488f74fcc7642314c2a8bf16f5ecfa257d9c9aa750fe51091b3125fb20c947f64d25356dca682b2ce5b63d4b7c7bd3e0134a24b89fa4186d33c03d2cb159d250d673248813f6eeadfc92992c0fc77390f2288bb910c69ae5cb86b4e1010df6bb312b86dfc71b8c5ca2b7657cbcd6b9a002552320f6bac39d2eef0bf831a7e76c3806444d706977d05a16a57b1afebb62c171d56abfc257a315418b1905c3249e6a7c59fbbb491bd4f175903560035f019dc0d19a9ea6de60774918411b40bdc3a8892aaac4ec199e0b944cf40450fe720ed8bc832cb583f16201707452048fe2541e56f5fb5403147a53f5d8a972f22ff8be0b68a7308b38333a77c51bda8b7f32b1e9273688ab101a9c770098ec9d7944a167f99e138650b114169310b010bfffd5686ca8b0f38e52192e64bd3c0f7dfe66c3b5dccc0ad8c66b4d088f612cc54f13f39dba9699fa591a184434cd55d07e8bd1597e823ea9ec7b151d4479d4e1b782033694a813c8c9a81caaf2e06f2f866573000c422334a2dcf11cf850a4eb9dbb6e6dca7d776228dd46295c3c8c605e68a19c4283349cff1c4dfbfb410a71d381568c4269f707962d599a4ab0f78bc0808996cd5e2c1cd898586f383aa9698b8e0de46f461096438f869692ba0f8ab73405f48845723a60a795ea80ce19b5518cf47a59b1b71997af140ea77782a7d00886cfa2e948c77959b5b6578e4965585791eb4facab14d29d7e588ff2beedf926c5bcf36a3f0d9d90134873d72600705810efd3beff5dd389cd6500faa91926feffd8e6549ad94eefa1526a0aa2495dfad7ba403e106341a6e3f6ab709cf84638fcd9b4043688d4f51788e0507b56fdcb1ea5a58aef8936624cb186693094192f32b7b200d29dc2ebbd8ea12937e5d57469a5e40fca8a2d90e723a5c2d5079b5c5c16166e36bb3712561a4c2c89c5d92d155d06e7071825b854800a950af711cd4ffd6828912453ca38e052e249c31f5d3fbf400a3351112c197a4d5d6587faf19602229ec251896c3969185d8188469c390224ef45d2e9be48de9ee04f87c2e42ff402013ea832b743f980ce9925437def841fc38bcf0d3a11bc29558d0ff415c9392e5107de9adf8ef7fed148211febe779093959607a6977445dac4d6b35ca5036522c27e13466c51e0a6eaddd3d778890bdf74271a6d3618d1648d8ba6943bd9b7409812784155a3a4c862278faf8e55b5231fea5aaa231562010500521ae5b22e8d45a516c6c515aab88f0820308491ebfa8b65d12a3aafac38ea2d251fcbc976e3987bdd113d3b734953f660a9706d126af613d75ef9b909e644d6642219d76b2b00f1fa868dc28077a2e91083e9ea7d36b69f28df359c6e96218ebaee13fd10ead356bb8a9b74700516b93822c238de22ec9bb564bdb30c67894c8d107b47523f954c56daf8e8a5df29ee4a40372f0dcc75e193fa1a75b8616567b64532baad600dc9fac5c2883d0c5d1ddea9c15cee1701bc8ea1f23af721c2fc2baf41c8f60c717ffd143bd6b49dba94634a5b7a8d69eae4cf1c46dad66be10e804c95f846b5fa5a4522f41051d2299973f338e736d3ca658b622710294134f70a3a4391e11b979cdf5d5c07c55d003fbf744ca559781051cf6516bae192c6db84ac448cd2308e56f8f51f43d9fb627c6673e6644a5d5ff3365fadbc833bc0eaeb090d9a4c3b431b512194100ea5058663c0710f16a18c98287fec48073b9f4dd75e38b4ad06d4babc4fb3f6f46d94505a743bbaf8b857890bc4448b1ff10430f2de9fe8c6e8d951d1bec74dc90a11d17280ec95317aa1c922e8e4bd010d78d82d20f7f0877fa5b3db26bee6282776a92e0c0443113b5d969b8375cc6793264cb47ee9e1bba9f7c3f64d456b81e007510beded66542f62260c00905ecad5d2754d9b309120ccafa9382c517e5cd51a707458c14bf510facd1ff2eeb3f61641a462a46d954191d84ba2ac8bd0fcb8afc6babeecd807038fb5522cb41a6ec49efa9c54374395191f51e4921f03ca64a77d4ee0191574e4c3e3d03fc159715b896dad8c1b7d0c21cab07ccd68571330876e9efcd4c4f8a5cd427a4007ec1f2397ec177694f02773aba4faf0db2857cc03f22e17cb021703f2826816ca875d955f4b90fdb5c53304f4d0f5f1a0140d35d08daac288bdceee5b01ba08d1d11b3d4e59bbb82caf32d619398aae807fa62585902d39f8acd2e9d773f3a86f4dd47aee6745c1cfed5316c12410ac2e49cc34a180ba4e73eb31cc0f94a0f95d2342350be12d2fb73a4f998bc34e408844b7aee5f74c427c3a1ec1fb4e7646194735fa3add728612ee18ada8e30897742b10cd28398726b924eee2617ded7b0ab842d37aace71e941084d8905f9cfb6983cbfa422701f45ea9276a88c473de52341436296f6d79e9d6161de45381b4abcfb8049d33c4c8821fb8677665297ddb750b480eaf6117113c511148e12f2467ab7d396255d3076c15ef547dd4dcfa39e80145b14335b1a98672feea8721edf3385f2b03c68771b670e14e7b11018954a989823c9d4c1832d42114bc0d11edcaea32c620f74ec1a61ee852120fd9dbaee39eb9f46a9f3b18306d9af9ab8ab183061cbed64223bbe1af141a12150e80d787e40567232cc5b55d57ef25f93edf53494fc879a23781214db002f2ae5c2439619bad6c72d4c41d47e97b04ef9e0f12b8989741af726eb7cca5604e2f9cfe43bae55a65087fd590b00614ace454d035f25d2cd43ac2cafc592c5e1b1d988e3d91c4449fb8ecedb073bc239a821b72ee658bd0e39a88566458540dc1ffa8a1ef6068f8dda37d062aefea6b51563e32607f8ed117c5cc0299e841b63eaca46a91f66392b18ae7f551ab8eca9f3fcb3911412c0712d6c408b60fb0db009ba318c25b824a442b847c66d9335864608977974c310206cb7ba4310064cc97d2241a0fffc4b6c33d5e816e788b91d90596c33596726c95646df4c2f285803b3be41bc0c92dc4720f5cfde842ed8f6b8fa78f723dc951c15a0c0147be6d35cd5dea76c472a9a1872a4ddd93c530fce9abc7a73fea102ff17bd0137011968f989617ba3e32b85892612b18e1d29c75fa4e7ad88b168202fc0c6dd7e0abc5edef8651c15953cf2bbc6ffa6621dfefabc505c54e4b84713ecb837c8cf337e21251b939d94419065d340bedd8ca38504340a78ace34034d3fc450cde35472c437e9c360a27d39abfee6bd9ae3804303fee26b53b8c95e03e4f5d0adea261e09c9ca1bd42ef756ec51edcbe61ad08a0604962eb7f9f9d020e66f08f8648bc815dea1d665902d0af0cf95e003dc2151eba436004752aca2dbe48f32390967d0dbc6bd53f6cb887a5283300c16eacc555d2c03739767652539ee5b6846f0250e29abd06b668b734e465e2a208bacf74d23e2862fcce7aebccc699bf90b9f2c107a6d4e009a2939f72500161d841ec590a840f3a256b42df7d19949d3f58d03ca03446c8a2c18f279814459adb410e4cc3692cdcc8fd7f9a3597ba943b4effe9b68790a14562f723f822e20b51ef5c480b1586f27131c30ea7f116d8d4db8ddc0c7e366de440a46cec341158c1424e0cb53872125dd9330a9c9948f637d1e8951269ab9c0ffe95d82cf87b99a9ad52a1f29ea1713eb3539e56e026aedcdf14fb7706770fb42c7f3739be903014c9168b773733660ea7473d94e8de8f6fc08891a86fe241e10a52b7871cd3b51e39bdb42cbf1c4d8b832bcf148cd40a110c5bdbd4d296f1887d25afee99e6046634881f73b4d556f84c678c5329e4f97a4db4acf044e8a8f609cdfe36a8beeb95844ebddd914be637d488edf06f3606c439212acc79f93a768f19d2734afd4201e737489b6046af2892a8b5c47045b4fa1eaf8244eefb6806917179733ef2b70a1583ba3217076f54077d2d72fbf2761cde0927b14aaaac5e832ddf080ebb39891fd80b79b280444145a922f05f5d3b4cc1583e7f4dded2ca55c77d05a602b80fdb78f6b6b138fcebd1a028854e1af5f71fb83086341aa86d06dabecb58392d5877105af368dd98f5f1b4fedf5e34fb58481b826b68f39286c2c75df5e57c3c4d65deeb755c3f4b91470c5127c5a904ddd702e8b9ca1ee5a241d81e27d13a0a53e915d94591be661c0373f04744a3491e8b581f2cac82de49048e88f951dbb22ddb0d432a5d1edc015fb357f66eb1e27112db965857388ed07b5365e28df588d6f05fa14b9b8288df52bb9a16a9da0a8b4803dabadfdf25345d1f93aa6c14572636e674d5563231407c1fc0fd2f6a5d4d7fcc60fd74fd684bf7c2b645e2ad33c717eebed7f85f431b236f297a729d41855ad2a160b511120713d132d1503bc34bccc0d0e3659dbaa50318a0940fc06259e96f969158b714f38829d0e6b3c903d189a24239e0d96803169aa02dc28fc3712d57955ee043384dd888f98eaf0f6bd2f9a2fa1423f75b4d441d93ee01a87613bb42debdaac81f8d96dbd735c074f4f5a21eb825bd77dda747c86292450653d86236314b9b7cc3b3e81427af8780445101e8144f8d7a164453551e2f9fe0a30f9db21fcacdee20682ba8b1d2751b2d85e138fa0511ef5aa0f7174a68b552ba25a5ac8558e2e90f58846d2b1c91e3aeac1884d06b5620a0959277cb9965ea63028ad5cb8b4ab702d01af896daf4879b370545d2da44697975dd8039609975dc8dafff39b954d9179d33614b6e9de2ddc962b93c1297f6d0d4bb280ff032927c5f6e854864689625dbbc6b44c19736ac4b8851361ef3d3b9e7f0938735c1c47e64937768e45455343183b5cda88dc2adab56fc3568acff43eb74b42a979883f742cdf4d04d6ba987245fed9e49ec7e46e86892824a6c1997ec591fab7b9f63bd04caceec3d7358f137f48a15aee622d02e52f5e2d236ca7f56dfc8e4cc59e8ac0fb068334e00633ca23d3b0fcffa4fb337b1c34e0e0ffc9bf941e22c24156148404c20cc042a0b63a54bc26c831763672ead63c69324dad144ff8672301bcd519d6ce4cdd178ddee50c949663a7cd8358b7581c4668a1e91f01b65194b12b85a70227dc7fcceb6c770224ef9e0bbae0b89029d662ea1a67892c90b2cef5c650cc50ce11464accd343e695b8fe47417e61b61f31da2dce9b0160bc1d9cb8a6525e3acbbe704fb078c8ac926adcd524d448fd5be3725bcc8b69b4c4878a881b2cf7aae4c1511115b193eaf3ba878caede66168bf7cd35f19979f233ec2136c928241fef435b6e49c18971d70643f989a51c456f031e2dd5a5eb87e81df865743e895b4f52f4999bddd451fcc4add147d6b31756792220245dde2ba59c9ad0e290729df8dad6e099a1413353e4de06c2fae2fa26f7adb59bed124df8f82acca72c581a78c586259276648ad6eeeb792693465805e18979ae1c59a77c69ffcd52c14d2d9e24dc2204a5a0a4a41a910284c15fcbba9eaeec7b4b82a4e46ef869c56322e4b95907e69b8ffcdb5a87e24bec8733e9979650c6338bc5d0298f1d254736f07ebd2c6905a66a7940efa1e1090b1e031f34b8ce94fbe8b344110bc9295182760b004b662efb50b0f253378005355cb48e0c80979d58ecfd26fb254fbfa3772435cb685b5b5da7acac5d65cf23a8dd652cc2c618bf05be66edecd60e58a8e45eec2be02235229bc51888f15b91def4a9bd6d704c58a726062285386ddbd967444b0fe4106dcfc43a81495f4ed7e501c2fa68697ffb2a7ea441f6a8985d9370bde223b2f8452636fdbade353ef7ffa42bd0b265c446520391f7d6ee265936039d763e7212da55f3a71bc70daf902b0ef4c9b33b1f25d15fa95b764abcdbc2ebea397810fced22eaa9f7b31b73e75cfdd72fab94d3ad42aebd6e51cb92cf3ffa4d390c1ac4caee5ad562475a36c73b9d6cbe12546db5280e0744f5ddecf1497880a3121a1de8cf7bd3ca9cb2d918d1d5b722a21df4011405e98076a69a82a3c7520ba98b040dec323ea44aa13bb021df61c32283987546da06107c88ae161e4d9eacc44e338f30dc1e5bbe792833fb7c68b12f3ceb08355e6ced1fb721d7a1bb84f867e31629d192d83bb2447b28d0194418d8888a4c35ebe0aaa0a157ca5dfa6223ce71809a7a025cca073918be41acdd5234c932695fd70465d28df0355e0f971fdb541f0503cbe6c28cb4d6ab73a070c73f74aeedc008b961379cb51a43f7ed554bdc472523d85c2b2281184a11d096df19a2d8071348202b44c8f1b596e1045f2ba30efdeb4fc9f2c95e72d274be436c0cfd9ccb5f2127fa3f1dacdb8fbb846721527d19fd7b22a727f289062acec91df63e8db6868453e991cc7a59c3babd506c6746bfd55378fac53d0b0a6b50ce942b88d25b20f11867ee6ae54dca000e24d4e2d3107df4aa6235be3e38b54d80429950a03167691a5034b17bc9ed0c79c80d7ee570536ceae6ff1e8e06b0f820a8e0aaca67873d92c6980dc590333fd6e8a24b3a076aca3cf7374d5195a8e5cfbd47eb918dcf6726077f608bb7fd93f43c3693fc77349c99de82682cdd91770520c60977161abf4b4fc304a223557321f68eb27491cbe5c1f014f574d0ad9543e84e63b7131f37bd7f81b2aa28a97f0d7f16f86b548ea0f8f8c5fd817393f2ea7be5ea648772ba38364778a1fbe769bc7ca6753847fbf56d6e8a4cf5991255bd581630f59ac37b2dd8eda3b0c40209790ed9238203231076a396ae84aca64d46726f0e588824b5a1a10bf69be49351b68dbf454d1a0c7eb59778e8c9f9389f1c7f1c6f449cb230f9561eaac046fc13e8fbe009ae564262403ad3d9a63bd58b8bae7ef7a153c443fa051b85891428057e6b3debdd62131c3dd438b09e743599eddb695617cef1adde3bf64ea7b75147e0859eb8dc1237bea6deec66653da370d842ccc8dd70c908abc7adcf18bf819da19000d4870e27d8d28f14f5fd3df0959e1d0e36c21ad32cd7985c54507794b2ca5b776b98f204f1933b9041b27d598dcd600c4a9f22a0a1ef6375a9e5aa9f7b81e6326ee3b94d7161e2374e13e2857cdef83e6669b5ea12958615a4349172bb8a1542387f33056f15b72f99a3310d8689b57f4191329509859113cc9e6bbeb2d9a12ad41bf1291c0b188e5fba8d5f46cb4b80964ff7987b74da706fe24d20ec97878e5e6ffdf8b09a301dcd01d613d999173594cde92b1b45cd420c09b84ae1737e40e06699604ee4851d754a79dbf25c8d5c1139694fc73cd9b5b06ec1a6a437a25105743a9f4578b5202158c43b49708732c72cffc6d806a9bdd8d4113ea58b49fd42bcbb00f9ba857acc31a4b51879384fbcc75677c8512319c6552aa84f0f40c0e5a625aef2be8ece173d0e2cc35fe25238db3f07ea6a3894974372e43dc5e7f517c7b2d089421d17ab7822a50569423c7bfc33888cc2c29e153a5536679c36b2350c8c4095bb0d59bbbf6989459af3a82fd1076834101fd7f9e08399a5c281cd867609e6247370b2180c729c2fb73b464663a2249f4e0f59d92ee035e276e888024bf85932841534835f58c692a39314305a6eea25ecd242d3f8b2debb8defd826d73945b1d49e319ce91ec2a2588119b8fcba0b1f7975d0b8432d3552b86709991070599e63148a8946594657c758bbb7b35bf49a9c4bf308d38628710e988015d3d407521a8867d24ad944903006a75f6ed27979e275ced19e4b4f4381b934b9ac2a390830e96321404528c6644e9a0117f5903ae40ae705e7373e7f16efb352479ba8e2ac92590c9fd190fe6f8bc630040f194a07a03120e4ac7def0ab5358f7afe4bb35506389990cc55077a06b0a4bce513efe37427265eebdb75d24564e79310530eab85048bff1a83b33a11cf5e2e868b65fb3a18672500e7a258692a5eee50cc7763a8fe9f027de66129061f6a4f6f2f4dc7789f2a67ceb7df5aff1853b7a191e5da8be123a13d1060393dcf50d9b1600831471b65de4cd9398c69c3576d5ee6aa42265f936f9ccf9febd3a4d08be80505e7c4f623e8d5086f3861ab686b54d8c2e4bbe228b0077c7cb7f96d7cf7038c075f0c27d21dd0651a663bc74bb1705cef8bddb899b5a6268b78a20f4a5b66d4f6e83e94fdc6d6efb6d2e95ba0daba3b311272504672de8f47ba5ee80beb0c024178dba9678723b62b9194ce0c94ef952bb90513e102930a8da974d5ac84efc36b85f02386a45b9a777b0713e6908c2ebc53b3e86968923cf88e23fe02ea3430617830a9fb508a1adefab3202f0badde71c5816e90abe7a770cefa87e1b993ab2e906b76345d0b17d464497a1e848a04fe5e91942b31cc1ce58f360af7d58effd1b890782029c38212c12fee3ce2676a11ee62b5bbee3101fd45c8672313068300314b3ed7e8a3aae80513fb2ecd6620d94f85742b7b4ce19f25dda90d656aae7a692cce7565087873ecd54163d51b5303506fb3c0edf44a03c164e433f6fbb4c83b3a0c292202dac68b3ec06216d8af5cd606587552bd39229d028e26b383729558ae95ad45713865f7fc70b059a6e207c643e21fbf2593498d1b04380945c6ff40dbde32c5758db69f048108f4b0c277a2b4f458f64baa734111e9c3dcc1a0f5f4e6f6d67445f560216644e76c9e7512f02b0ad0ef0b4db5d4de13229814de18a42d2502c2684723743bcb51ca780771d1b48fdd52f0c4ee35e946e32a15fe9b05996bb320067e874360b9fc90d30bb7e03e0f7b12a58768d4ee795d9eaa555c75522ab887360db657fc8825a0259424268e5097c02512e9d86069860cc8372eb5be493e7de697d86dd810190712641ecbea5d3b745e6f89e568ad1dd1f9600877bc53ad113b316323ad9e5318665682a33bdb56a48c7f78559d9d68cf032e1a45e324f00c3e1a3601754fb2b81b8b31ad56033261c9693b0ffae559cac489ed66746302b2a10d8e13bfb9932f3bd8df3f93fbc3d642f15fdcd2600054982b67d91dc57aa6658a90840199b92cc3fa34a5837beb61da2661b81a733b887e98912c31408bd630b30eb7485b83867eded9918360f0c78da653f016f6296ea8172f180e0658b73ebf8c82e96514d68b9039dfbdef7cdcd30580c97bb3727f9e36454aa672391554753bc920e7b29ee71965740ea71fbb652261209cd14e829af75c3973e6e7cb884234c11436ca1ec16223270cb50ae5b007232b7dfcf7f1aa11387454964561989ec585c478cbdc64089a567e0cd8acc7517e558eb0a542bf0b5c14fa123171c268fe5f84779b945874e4581259df29c250f3894ac1b8ed11910db0cc2358b879afc45aef79d632a1e3e68c166146432d1ca818c52a9c2d13c2781a82a6585f287eb4036640dbe47c1944b0627c3aa69a8106a90eecd76cd94ec3d8856339a2aa3a2a2ccba6a98f94213856f06d2ffd1329e470d19fdf5fb9e2ea91f927e5e5fe9dcf81c2790d8d784675a52e35135473edda3dc8162a3d8b1f7b66d4c2455778c5189adf4b84dbd256d4ab7d9e287fa86f6d04c57c734dc110cb9d80f043e78043b6f7b1cfec1fe68cccc86d37c4bcf1de6c991aedd8141fad00b7bafce762d8e5400252f052afb96068f9883f3516c198b15b903ede9780ce2f8a24adee7424745fbb892468c5c3ad08a3c462e1540ab87073dea51049a44f3f59c23f8c0d73dce53e4401c70ec7bdaac4dc1b6186f48264d39b453a8c7b6bb7d746ab0e7c44651e862053e1bc0f7393d8a2b5513f7940c58e087722d3692f4f4dd835cfc4ba74db4c6b9b413fa4381b16b1301ecbbaea81eda5ed37e679184f17d6fdd0d3e2be9520182edb9044d84325c3398263f5830331aa88b0934cea47e6dc1646ac14dad2b01fa4412f0bad429d0098d7b2a99f5a25e2ef789f77806af3338c6d964f91546e0219268eec21cb8568e0006d82efd23522b1778accd3e0c910067afdd94d59dc4c5b0e6a1c70f11f3ee638f3f8d99aa77690e02ea6cc8cabacac85fcf2cc2c9054063a057d43ef68880b844656e229dc9661b59b1d6ae413c2c289bfa1d2a9505fc2f46019aa50705e1abf9cf23192f5c1338432e41b6cf53d7aaa2a1a8f9b7d2a7ad5128f020b845607321bbb5c8c9d024eefbdbd2316727ff7a57ec5d2ace9ad555aae9577f5832f623b51db9ccd549c799c0528da42a78102f207e3d75de1515c8b4ffd8ae3b9cadfb85dcfa7ae6bdb593931a07423a09879cf198a3071aa7f3e797345f2ae09a658d8f71e76c0da8797b60461fd1dc684b980a4810e2afb4bf3c71492cb2075f84228d4477d24463f7c8f4f2f30eed4dfcb3df3cd4e267c3cee27f53cbef5447d3978e89cea2b87fa46657f92484fedf7cc170889847ec71636a520827c448c0d7aa6392878e9482ca35551d14df0513dcce511ffada4e286b1eba74ea04e8a89d19d131af62290140147d37109ff070a6521453952c4f725b21fd5e04f1d14d9c71b00268e8ae33c73c6ac54ca63899acc42fbb56443ee842f7a89097d9b1f9931adcb0c3eb4a519eec849356de34d1155ad5dcbe37e328ed6c015119fc1ef38a35c81e5ec8ed0004b09581adf96f6516c8db1326591e50e769efda72b9f89e387190ebc5d962ac3761dbb1dace6508f6a39d50594988abb6004eefad6688e5b74c98864192f52fd3d0910fc7261806774b002c737f06c05fafff81622ac1e45b0c45acbdd83aec6c52a811fbf6c9478d454d982e2f873f6db217e653076a6a2bc17f0df2d1d8f729bc4aea88711a3941788f55dd831d8c98fb58f104bb8974e2a0cd44241fa042d2f76d7d6dfd73f6545824f762a22b0d519532b337250b0d50093e31eed52be8097048f63b011f029cfaaed75641edcaf4dbb94fa18e8f30f80b109866bba91b5464756eba42fdbaeff6bfccff431eef67074f20b2ceaf3662e289bf43c78618a46a1f02a44635a5e636626e7c8da00bf277c878143c21187eef40dd05de8a587ddf42aebf6e776087eaaf56b02b5cca10a718860c4cc9cc9a7c282c5609f656e0d6bf4ef8f5424cf27c8033d818feb9e62580901c4605e2e3406e003c130276c0cce70711f17ed4d84cbd3caa63937e580e857f728855af7f4935bf332186e04f6e1781d9362a5ae4248c3207bc5ebb94fb1cdaff1135af479bee614f78870c4abf6d3be61a40e0f2ab995f0904fcb2971cd88a6b95fbd7404ece5be39e30a0180d57b761435f29cd3253401c6eaaa8f3e202f26a837c604e80c6e647f6cc14ea703f3a05fb36081105dbae9f89fb2f63d41ed76ba38241b8f0caba43375915ba2184dc4983c6b4365c0bca6b719d9c8771376c90056f13e6940f269e3ada8f9a401a68966995da553ae4f729f8f3008927ebd188e03553b0a78a1ae16d20adfb730e20c9af3238795d4cb731d678b8ddb0bdd73e3796d9759288b87324e67942bd6d33f94ca2558f62fb05572d009932445aa4c7f12d183e621af4b43f3f258c4cff6f6a1db8878109e0d902c92925131d9cb2199bdefbbfa10282e45c9e5fe5f5059aea9a94059e16d3a961d15813a168186275f877973726bcb25b9e57177e14d597ef57f1d6645c07ff7f8978688459467cde86d1ef1a55dc5d7cfd79a3d08249b5fe0acf2fd547b7a0eee4d0724e2a24be8686b5b71f54cd12fc91e4d34eff40b7e95d89e7402773e645d769f96eaa5b7cf2002ed11fbbd02437b8b8b763cc5b48200831eece84d69b9d41912478d376ce55a4bc13b49ab3e68fa111ef7c8f16f9e11de06ffe38b9e3ef813d0065aeb607c6ab89d4782b417861283c4b177bc35c2f16fb9ea081db29c4cd0e7f1bc148b0c829ad6c8e4b0373bebffc27fbb270e0457c173f8af2f412e6a30a5effd81cb415bd4ed6a9e23aa6871a5fcfc1917b6ad2ca6e1ecf524f1b763d9edbefda0303a858eef80d4c29c2c01b8661baf56d92369ecc482d850619880c42e8bfdd310b81f31b045d28f8e65b0f3b4bb27afd4e37ea3213eed5aebf8dc1e2c894c13e1adff1f7b4ce4e876ff788bfa926333c8ea6566c5c868625bb9da50f4f8d45383e27774f966560e5b4d851941021c75c23269c30871c6926f4fb91ad8915e1440647a8b36345b26fe92407b5284c55a884abb433681a573ea6b076d0c6241812aabf0a0c9767fdd6efef2a320a160d74538a346f60995d1a93e69739c7bad1ee2b1216685a67a713d75762e5e73ea221b64d057ebf4e65cde5895de72386322a7a46d493bdedb08dc1f3058e06a172e46bb2f23ac8d3eb15286e9b9450ae0c229eabf8c812c0fb9b0a3b1fe93e7ca4a1b71634f4c7107eb5a8fdbffbcebbdad40fa07dfa9dbbbdaebeee450ae94af12078a3f0f1b72ff86d0f091db1a126af222cb99a82587e39369007b2e19fa40001ddc65b13b1eea2b36f750e2ebe6419ee3e474c44800cef0b494dfd5ef4fc27176695a989a8b55fa1402f6523817acb8cb82ea2577107acde95ca8757c02631f2829fb24b17570113f0bf54d87f86764431744b95b01dd04176b970a7b000f8d2023cbd0f9b60775f6b60fc4680377605b4e215428ac3fd04b9609e2e24d875ea622abee9e87631e953655334df25f7456ed086847320c9c87711663def720c6cf7af780d175803437ca3c92e8a01fbefd243e4c55eb438377d2c5c4e12c1ef17da5f291be3ff25dd071d2ecefe9f06152aae94fabd1e53fd0ac8dbc7b1b83ddab05f9c0963cf49e533b8ed485b1e6e7a718a50b8447baf8374d784f837a60681e97c9c444bd28482b5181e04a076e1efea3790c263dfb749e38af796e3ebbdad6681468b173260e9f0a2ec0b3a339c15cce94cc6f04e6a63d5b80f690078b18aa314ad275f313858d0996f075395290fcf10b77f8ed4cfac361c9f6ffa6562e9691435a194e11c059fd00ba6afc849fba3306374eed715c39216929ee7798892d87306b917d9e47e68fecf35e98330f95956911b7e8f60e745bd72b27db1c2312e06eff8c3bc5b8cc0f5bb8d98b17700dbd526f0a883f35cdf01675222b85c3f2164657bbd2bd4dc1685396f80a8f652f4bb730bf67eec47ba03ea8861b6d7d0ec2bcb040779fe16fdb178aa3c746d792528d8c5e1d52d2cc2cc1b6f8ea34aeffd6010be1913604cc378bfdca0f8396a170e1443876fc5d644e6ba61d44122a86dab4693d302c0415644019b4e7c09f59b9d83cd5dd5fefdf69fbb7041ea1cffa19cffe70362850451f7628f74ea35d04047193b457950661bb29f7573911bcb9ef939b2354d6ddf6f8bcf163c75c39640aaa21a5d80e7d2c23b24e04d56e0ddb148947acd67ec0f6362d00bf7cd878f0e766c1f32538f58201db9e1f15e654078827639baa3340e9083ed66c64e94dcbd9d3346789091a975ce55ba13f9a695468b77268ca90cc084041deae8a3e9de20c58ffd695b08419b5158aa47e7b506c647cc5dbe761268ddc424a4d3dab77c4cef3a43c8db3ed07d72fa99f99605bdad893e6a46cc0807fc0dd2cedbe2d2c435bd72ab440c4d04b7fed07ee8b51634952c677ad03585f63021fbf1a2bdb11d20e543af104fd4ccf6734a4ac7c3cadff04efd69453215085cf14e994c4f8549be959282a969ee70a08ba2c1dc14a76ac4f47f9e80500e17b7f136545ab17507fd787c8b0fd48bcd803354d7143dbdca4fec8d2fec2cc320b140c981e91eda9ac2fb134decb56f235d2be370f48589aefeed8768863cf6394a3c8348efb8898e380303af4467f172b97a4e46ab7dc447d6750e95cbe42481b69176491f117b7db494296883ae90ed8626b8896453080d1ad7f534a8bc9ecc564b18e073b380960db5e42a28ecc5448f75849cf0531a4face634c4149c8dcb6b727b53a05edf8b7dc9f32819f80a3b3f7f7cc1182c5c821e63d2841187cdeaf2cb2a686bccb1807470977f953d8406021c3a907c2be29b1c6a139e748b646726dedc02ca938e6cfc83d7b6cd892827500b03432a9a55f626054e9bb249e3209328b1fcda7cea7ddda8b9461751a5f792a5d1a0f38c2e4d1482d40fa51ce378ae2013064a09d989e4e9121b732cde30c8bfddb8c00d1f3d7fb2bc57b2ab22d55a18b556de3573e8ce43d1c9e62109120c7aac61dc1071593c4947c2ab516b3c0f29afa74420ef0a140d68968492bb061f4b322
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem e17 : base * segment base 1 17 = p17 := by decide +kernel
theorem c17 : coverage base 131072 p17 := e17 ▸ cover_segment base 17
end A394543FactorBounds

namespace A394543Arithmetic
open Finset FirstStarterOrbit OMA.S_oeis_a394543
/-- Trial division with structural fuel. -/
def trial (n k : Nat) : Nat → Nat
  | 0 => n
  | f+1 => if n < k*k then n else if n % k = 0 then k else trial n (k+2) f

theorem trial_eq (n k f : Nat) (bound : n < k + f) : trial n k f = Nat.minFacAux n k := by
  induction f generalizing k with
  | zero =>
    rw [trial, Nat.minFacAux]
    simp only [if_pos (show n < k*k by nlinarith)]
  | succ f ih =>
    rw [trial, Nat.minFacAux]
    simp only [Nat.dvd_iff_mod_eq_zero]
    split <;> try rfl
    split <;> try rfl
    apply ih
    omega

def smallest (n : Nat) := if n % 2 = 0 then 2 else trial n 3 n
theorem smallest_eq (n : Nat) : smallest n = n.minFac := by
  simp [smallest,Nat.minFac,Nat.dvd_iff_mod_eq_zero,trial_eq n 3 n (by omega)]

def fromCover (n P : Nat) : Nat :=
  let g := n.gcd P
  if g=1 then n else smallest g

theorem fromCover_eq {n L P : Nat} (hn : 2≤n) (h : n≤L^2)
    (hc : A394543FactorBounds.coverage A394543FactorBounds.base L P) : fromCover n P = n.minFac := by
  rw [A394543FactorBounds.minFac_from_gcd hn h hc]
  simp [fromCover,smallest_eq]

def faster (n : Nat) : Nat :=
  if n % 2 = 0 then 2 else if n ≤ 512 then smallest n else
  if n ≤ 262144 then fromCover n A394543FactorBounds.p9 else
  if n ≤ 16777216 then fromCover n A394543FactorBounds.p12 else
  if n ≤ 1073741824 then fromCover n A394543FactorBounds.p15 else
  if n ≤ 17179869184 then fromCover n A394543FactorBounds.p17 else smallest n

theorem faster_eq (n : Nat) : faster n = n.minFac := by
  unfold faster
  split
  · simp [Nat.minFac, Nat.dvd_iff_mod_eq_zero, *]
  split
  · exact smallest_eq _
  split
  · exact fromCover_eq (by omega) (by omega) A394543FactorBounds.c9
  split
  · exact fromCover_eq (by omega) (by omega) A394543FactorBounds.c12
  split
  · exact fromCover_eq (by omega) (by omega) A394543FactorBounds.c15
  split
  · exact fromCover_eq (by omega) (by omega) A394543FactorBounds.c17
  · exact smallest_eq _

def geom (p : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => geom p k * p + 1

theorem geom_sum (p k : Nat) : geom p k = ∑ i ∈ range (k+1), p^i := by
  induction k with
  | zero => simp [geom]
  | succ k ih =>
    rw [geom, ih, Finset.sum_range_succ' (fun i => p^i) (k+1), Finset.sum_mul]
    simp [pow_succ]

end A394543Arithmetic
namespace A394543Arithmetic
def mayShape (x : Nat) : Bool :=
  let t := x % 128
  (0x2060216020603170206021702070317 : Nat).testBit t &&
  (0x526583932c54b97 : Nat).testBit (x%63) && (0x1b79ea1bb7615e7b7 : Nat).testBit (x%65)

def mayReset (x : Nat) : Bool := x%3==2 && x%2==0 && x%8!=4 && x%32!=16 && x%128!=64

end A394543Arithmetic

/-! The four auxiliary products in the following block split a common divisor
quickly. Their values only supply candidate divisors. The proof of correctness
uses the divisibility of each computed gcd and verifies the residual prime. -/
namespace A394543Check
open A394543Arithmetic A394543FactorBounds
def h1 : Nat := 0x1911dfd4bed4a0f4f56f2ee9212eaeb03e2c0b99e0059a658c63c8be507f4b5ffcb9cb4e31fb05be6fecd27ab4bf009a76652989c48c368733e9414f1c667bb077e15976710e2a44834722055fe1b366ce8ed2d0a9e713cbfdb918b21d64b67cd3af61fc4febb93df5f0c0632158a4fcf62843ae58471e8177a6b9afeac61c988e267b76a6d119cb3906b708d2b98b87c41039539ab8f098dffd93520885a4e351fcecd3440ac34896160c90ed9620ad181c709fbf59f3c082a065b7826d803ea16a33a2a26e770c5ac6833be5b7bf8a1dddcbc7c5a49693a794e546abe7430c201507b20decbf8c4c2221f086ad6ad6a4835d763664b04f61cc55b269d9567798958266a4ce8d3d70170d267c51cc29cf3516a0b4e80aebc153d8725685bfc88e4bc347c0bba5305eef70331173f5815bb188b148062d591d91b5a83d870ca66b109274941d1687cd59b81fc274aec4c2f4f680da60670ea1e53bcc6a7732f540020c25bb9ce46e390edabb77e02b991b364995af09c71b5e26daa2c8081b4eddc228bb50008d9282aeff99900c6ee3cf3d694364c3f3ce93618c8ea8dbbe9e9af034c7c11740674e89fe4de01c4624d0e17ba779b6c28c7c1c0597bd7e8aedd70890a439529bc034a0aa3bb217eba86c7e5096780ce1fa8162c8234f4a91f696a787ec4e38318e5841195aaaa2d6c10af9db1c077b0711b09f938c7e553e1d27bd8c7457dae3c1960f5799cbb0e1447b2bf198e1cf644bbc2f600d9461cdddf60a0581dbaaef75485f811c0ef3fb77ad7511daacc7da4b2e981a58cef0e2a1379cd19fdea56ff01325f57c92d0977b5b9bb9e7f774ef5fbbe06f455af2ce9895fdd11ab6d015ce0e36f662489872257bd50001d3495ae88d1fb81be8f51460c0692f77fa88a7620dfad0f309f984ce75bc59ef6971c29944fea535454ed083044d6dc98a36fc44d7944f895c5cd1c07ecf659a7bb87a4026bb684e0af8800a22423534e03e4cfe5af2aff8ae4fb892853dd14bbe4d3d38b6872bf94d31c251e89b5cb0df7d57f2466d5e3749363dc6e0cf327e76e450b315d271461ebee21d081b99e15836c626cc6b4ac892250776794f4f626599ebedc33b4c3b729caf075c9676b258089090280adb0ede5d1b366b3063ffd2020770b9ddd41c198e04967810e4a3cd3afb6ef8dc209f39d3615e2a1ac6656641db108692e7de369c0e144f1f7c544ac040a5691813d3e1793b04cd17a5acb84f39241d24cd03b4fb50249209e2eb7535d5fbfbc796511ae43a32d3f79632a77f815e0aee3936f82dbb84af8f05deac37a3e9296f0447f650f17d1992c578b1c330571c6b7fa221f1543460ad5a9d5b6f49d28af1c0399d26f0c3e5d1c03a066aad1d954fa2e0895d60a684bde0e36bdeace61c6dc8cbc9c1c21adfbb8f160712a7cae386014cb07e8bf133e14f3f0d352682be34fb1ba5925197cbe59df0a44fbfb8a4485288eb5e17e74b2d41bc1c0ce966922834d159757811e4109949c075f377aaba47cf28cd1e1c44fe655c74ff62d88c773ee83c14825bdef8a0ed74982678f46411b78b7c30993101e80bc88929faee0b054bf0bfa041ee05dc445c404cb705fd3b8c1127f7d71d194f314d0ab0a0c0cc90861a33a03dee478d7a2577f489502ac501d737b84cca2c0cb06515014441ad57dbc84f46fdd49efff583a4415fc2120bc2a453862d88efe1a81c24ac9040235b21864b35504df9b28bd60f5b18c419207f43e7e6f8197e8b1462604cfc751c523db03b88378aa8ee96776cd055fa5ed86d3b52ac2d5e7bf0f8e08a89baa09e7b41bfb4054b02cf67c424e81154be93d623f03a22e61c48817a371e9088b217501bedb9c987ce1b50aae6441942d4085f152c822637db292cc8811ab4548584ae0579bd361783f59e713347c315ff1bf1127f75fb850b9662f937ead543daadab51c9e2233acd092e14609ab38fe2530bd589a785ae66d394b278742624283ebea06778ddd2d89ab9741981074ce62809b7cf86b5bfc31106dd9c0b43064960f6260589d7e63dfcd4e2e41fb8de7307a564e96fb43719c84b63cca4ac24ad579ab2f9ff8c5800f212b39de898d9052120433c93f1e34b165d66a875a325487851e016d6b8c3372396e4d9c45fa48485bfa6ffc102114635d0d376215ccb033bb81dbbd9e0c35ebe5f367c332cfe7fbae8d81e68fe4914f788c358ad269bf825212e4f850c44acc08353ec444a6fd355617959e3a1e19183845291873ade529b84feb37e6b6b4651224263f7c9967f899f2a39d244fae99b37b6f33a49d3d809315810dde1a6dba1c69d2c6f9e12c3c0eb814f3d9ca99c625bae5fe4f029bdb3a6747639df7adcdc7f52b3445c94541c50bffea7a5f720ab24e96cd3a45710ed562e778a99a13e680d0e5b0f55ed8aa25264c34a43fce41c51873c2c728da1badf5519a83ccc36fb51bb84002f4020dd64859c032eff2dff0d1872445dabbc9df99b594de6e8e10f9f1dc0e3928d369ba2a63e57a248036b6a17e13f781c77a1ceac2bb5cb26f9a9512f67aad528be871c4146e641f9ce5c3520fa1d8d544ff2354c1ed2dc19044fe4f4d6a065fd141298cdb485a71a483e653f495de0426fd0b1a8b9a6cd8b592de0ba95dfb39ac76119ea0df95eae966e4ba5b95a43f5ff3ba692c9965a38c2763462c29fbb2c57c9fbc55ed211dfabcfb0b093e391449bb0ca16b546dad5e844d3763e2a1b491c71cba092ff48d06d8d78611323796796f7a63ca7d18655837790547c0d2365e85ac2567d0c9f6525d1ee5a07b571dc99941f39eae493228503d2e48ae804f883f3bd21825361a18c33a50ae02abd51a50a636227246841d9b74b44bd0a5fe0e3c20b197c82d430d23f2994e376218d934e09fc7e3266c4a73a24ff14d2928270c25164cf15219ea4af348a98093f2bea3869123903ee91b2a2ec568283613955ddb8c158748e0f8ccfd88a30f68c03a37450ff4dc8981eeb1b9be9d93a811930b257d183f3c9acae12022d39ce1f6625d635f693b228f0cb6509a50b8132bb19f43b020a5cc99a33187e139fdc0482669e459dbe4118bef1d11a6bf2ed8606ab1eb7b480704c1d78c82d688eac6474ed721292eeba6974c18935ae9b3fbf1e55c114db80c3491c40fa770d08d0a3896535513905c15d982b497119f4e8b766a77fa7ebcf0f4039c6bdfb6edffdd005be5eb4beb1b08a1e154ec68e5bc213a0ebda43e66beeae2a82afda82b336cdbf8ee3cce52b9bfef67703d57ac474e6bb14e1b9d115ef93d8c4782ea64dd803b16069a59ea531af29b33f1edbaefe7c486133b258202e5b6913cd80a5c4efdfa7781493e7768d4db60a295ad28032f52c3e30229b1cbc998f9d00cc2d75d1da7a4bf7d75f3900a5663135ee1fdcb19b2b0c0a10c707f2317139e4cf83aac40f5fc1e264548066f2daee67afb046018e59c0e7dffb7661639ad4b6f9dd5cf3441e833159a67e285339d2340d330f2f2cd84d49ea0903f0c8497fbe7c0b47188ddcffc49f6aad084e698ad7e80d98b8a022b7de1ed94c6dd55c384bfc2af94995251f7c72c15a48923ccdba2a643e2f72be7740ec4f6783c6e7432fc3dd55ce3ed239ebce84aee69b50f2387358017b2ae2f3ef3cc86473f6d1a20b6b6549ed4c4548a70278561b8f20e1bf4ef0dd55465484bc033a262a2ab7c6a6ca9f00c70ea63c2104862a3b4903d3d86d8394d168e2f25fe909b21d31b421ad68de4db396a778d06270496e2732c27b31256daf97cb61caed124ff9ad98e3c7309710e7e30a023b683e2c37187894bc4f6e83aac9785890db7fbd2316e574f95a0ae7a2c8a72046ddbc78ecddbf9a6bb00297283f2723f2bf1c12e7c17a7b0ea9021ffc04a037e3b700f02f6a983c168710931ac5f2a11b3f6b4a3980e793465bf7873f05006681c43ad9410d87b829f060f8fb799e63426645f83c5045ba3b8304d7639297045333c0a5f74a70475600e6b6d9afd29e71b997b91e0ac4b4e1d3e2ab10a2ac021b8b0b5fa599cc5da6bf4b430a6aec508d1eab1d9597612b07a82009cdeea25da95ffa5be8200fb39089cf0ed318fb96af2e36b608dbc8260f9b811be2150f314b2dc23d85482d53317f948e4079710c0a74692f12983872675b8a6f397574a128b0efa3d3e61ed29033d8c719b12dade85dc4cc72a7e4c13968d001e7ed0555e3f60f41af9b4bbeaa9999bd7793cbd83f43524711911f6ee891982620c96d5bfb5b410c569f3980be7d8625af6b98227098eae27a2f3353f0804af63b25846b92bcaa2b8f6143a2fadb2898d94bcbdff12c647ac2c6dd939e02024d570d7d85030db4e7cf38a773168c2a5c753c89eec8d99bc1aae495702ded90c01e32afacc770a3a4bd7851bcd3e5cc3443a08bdd950eb10842505dc3ca5b170bb7c371ca9e0315655e3ad74357a38990d2b2d6e6d5a9310a4b64516fe6b72dd4e78ab36f7dc51d39bea687bf8b9c6f009aae55c9258abeb7753ee3507c323d5ad9fb42d5163514a76a8b07ac8651af7c18184d1e720e8cbca7eedb2d04291e4f4945b87ac41e71fce6b6bc927498cc128c07d1135bcf8c98b4d1dc9a4a7ba1569ed0fc0438c8c27a7c6620c5f46b9644fc6d4f4bc9599e47b3d8847f6863f8bc1904dbb575cefec561b924316abfd6279540e34dcba5b6ea165d2da82b26ac615a678b87ca9a32c891b7400c6a1be2592e37c87d027f63e9c33f68bf861bbb44803b0ca24ffa6dd2a4fad0b9d1a143a0888e451b0e96a088118fec89771f3927778a4d66fff67a1bc8c3c0a1975a440b3bce0c1db343e369f053f0b8486abaecc5374f106179c8d9f69ec837d1fd6cbe75220e1e9790d09ea9dbc5b6e1c10b605f4fd5c33455f8fdf8e13ec876c1a3f522c39fc0c3cad544fe55fe96836ffad961a2ef53dcf5dedbc60b46bae5f808d04ed8a72a4d47dd5107cea1a3200e018d154526a611ce999bc1ccf7bf1a19ffd5c9efbdfb28dc11e9bb43358305f3ef95d1c79d2c3de641a99f74457b5cd4ec6fb95c274c7c9ff15d7f49f374d3d87823c4498e78a71f2ac579187dea5190d19322a5f98ea92788ef3816b5173a143f9415519300a59e4f4778fb29d87a71c93fe1c920f997ae0f2f7782ba2812ae06d506ef7aa4a898d42fb0a26247d57df7320441341d91a39bb2d0896df5e6841b53d247d1666901506c9a41e486c20aa9fb1a475f7eab592d625128c638863c4c021c1735b4405618a54e932deccbca6a100021a5913549a6d1b9663b2425f75d90aa613ebef755ad353f8812ee63e1d886ce6c5de1ce58bd3dcf1a430b587895ca3806f9e241f47eccc45f6c8169f98ed3fbe415028a12f77d119e9f8e6658c4ac56bdefe003e31763fb06d0a91a8bca682d5d29872f1780cf1f7ec7434e86be875f6e373f8cd120b43101102efad1a89515e2537ddde59192be38df954d61327ae0d3938b3614c0373f1cab1e27f9f95913d91b32c0fca82bca47ee33f24c2d71ab24209f24711ba2ee27717ceeed98e2d320c041dec4805a9eb2d6d4a81c3f99354dd55f69fa16b27bd5a982ab7325d286364e619cf505812bd5fe086c367bd51c231804940ebd4d690ca2122046d1412222d256ef316c90b74d9eac8b6031ea316bfae2c7ac44f0b94c5c27df8454e17ece6df05cdf9cab505ca7fa4f483a506e2cc9ef76d9580e6b8467f4477abefb696ae05b83120be2ae3105598157d0b1ec0ddc2e9d46491ffec9a73dcbad999ba389c5d515a26a83f802b285e106c5f60898f9fc798f2bfd1b9b1d7392d3e20aaed7af28906f1f538dcabe00ff079f935e89d96da0b318a08b257de63000e79c4dcfdcc6314df8030948cb24052fa0e539c63507ff31e8e8c752b29847502672d88978275b4aa66cd283f27eedcda77486a5d975037f030deedf1ddf077de51ea41fbe3ef3125d40a33a76be846fe70c7ee0007168a60dc04a4a43ad04f48c63024bb97399849f90cda0c7b7c2bc49f14a98c9c307ceeaf47aaf38e2614110c9b339797cff4d50cbb6d3014f5981fb6a0542e40c687096be749f8561468a7b85d2ea69cd53d5fe5f5a43d83503449c45c0b6b47ebb640d398ff7ce86a36fc19520767933fd169eb9ac7e052985e82164c126482bb4dd375172b3716763a80a9a808ebbf971d26d75bb829498b5cf6fdceb8e8fcd0c9f5df2b9ee23ae666e0f306f92376800a333ee1c0480cf4b691b12b23bfa54263759aa52edb6daf13500e3144d4713d96c0fe2431b5ff26cf84a632b6f681c8e5f936512bb321fc58c8a480b04af2cb5a51a9d79c367dc274daaf6808491e97063c571682b86544ca0a8d6d17d1493c2dfe69f57ced4af66befb8879ccce17ce86b747cdcd31a1f913abb4dae314fdf111acf0935e2e2f5a00820173723d799129883dbb2a207eb70a9e9d468be74fa775f871a68c4761f83428c70f82c5ecc96f4eb1e5f4ebc1ec5afcb0b5057cb7bffbdab184bf9440b295cdfafa81f76059dd317dc3a315f4f58ce0e69209d973581fac3c01dc0355e9246d7236a97e9ad954f9310ce2f0ae87989abb0761eb159bef52850d01f9782efcb4dfe77d0e39b89a50beab1f4f04a4445c5cf3abc452ec0e5c82b7e1dc7b916cce849e10aa0670e65ec687cc104a614904d6b6a6e070e64765b16e4fa7b37e4837253cfd194924b76f9ec45f05e67eb791422483f72032532f08a6f9100432cfdfb09780234899b30a800415eab8b1ac7548cd57212f40cce9a1b4c1389a93382dfaa30542735e96867c68e8317c9c4bfa251a6ec6bf752b752cace5b3004ebbcfaed7c4e767d821a5b93beb0ca5c7ca3b503d13c7bb3821425613ab1e162de6c3f8ec6cd3c624dfa0b74d85ae4c0e7c6b36a99d4734546d4ec54faa54b24c9249998726928a18f2d918e5ccd25e8dadad762fb2d3b1bb6591c3a5157d4f86852980486e55dd37a7fddea6d31c55d7fd425c0926d02037a695ce177c74d9524ee2d538797e3007b3f67ba6cd5750657f346c992271049a2a51eefd9775cb39324eef6a07d12ca70a9a6b59e841e94612b70e229397db486c9731a40219c13e14049bd0b00065b7f22afbe6d1029a699e3d0011deb150fe11cb2d88e612109de263dc97a211b2761b418b055f705a9f956328a4b168ef1f8c3ab1a2a24153dd4053f12351f66c9dd1d17e26a22482fa9c94888d5d2200281f3118e96d9c46036c12e73a85b0e20da5ab601afa4d7e0e3aeb8d73b13acce48d2d2e016c9aadab3007cfa271725950ac84844f5a653f59dad34909d36cb228a56911bb5ddea2915b2a905e5ca1cd91ad480ff018e06a6b4247f08183f674cf074f513e22b5e445ad95ce64c40e69585d7b9704b734ffdca0e6a5f55a7210175b6078df95f557c74962eda8c1d3a17ff4b56fb62accdadd1c4cf65d569342134058cdc3ea50e8c6e590d2d4db75ad8321b6a1b131932b5064b3e36b679c8b6689c613847def572f3f82181fb301bfd68911445cd57c2c5e1a2c894cd58a19f72faef25ed3e93511f46bda4ec2815a78fc9f82f999a3347989d9a3ed80e02b87396c8367a878bb57da473bdc2b7aa1fcb4183fbd934e07a6ddce6d3d56d1d6131f632d565562c2e1dd2ad3d48c256dab5f1ab271aa951ec4c625f836f82bf3817b6ad225fb40b7e7be7815b17560d958e2453e8dc9e55b6dc508e013b207c7b7fdfe38a626e7eabb23b949e09229bbf4d4e855787c22639acb2724858508cdfd293ed1f587a681a743bc015c9b091bf07c1f9d1ef997f8d4bd45f3fcb068930be7e3a368a0ac004b6c468857c466469a92d15c62a45fa479a01cbf028462064a48ee1425f8f719082881dc29ecdec4929f1e348abce3e38b7f79a9ef13716302bb41ed528ead7ee5f051fe73b671b99054b37efdce11d8666b7053de518cb7895dee23c7e97ec5928ba2bcbbb6754d62c1f94fa1f06d5ffa86d55e72b7782f07abf88e5d0c73f69d2bb99f819c97d81b528a26bdd6072d8169cfd013183abf9a299ec262e45cfd7f4a24dea9a5a084a48e532e040aae29abb04b23a9fbf185b33288c5a4f7cda0dab1c537132c2f02df94a14ab5c102d56095165c5f0daab39b2f594f8ac64cbea5f1f470c1d4813396277d1e03221e4c8e5321ca8f8a8309b2882b8a7064b015102d84aeac79e387bf8c8f48d978352c5ffb0d8c9bed32b583b2ce4a899290fdf91079f97a49a224174459071f0a1ead234db293581414bac7d5a9b8613c2f850438595373428acd273ea22d276869716c7ad2e3edeecc3b222aefa05fd3aa43be80b4c14aef9265471bd5172ea10fe6b54ba134a7648bf02ec18dae586a08838a473a9862d4154ccfbc02923f8eb8d383e2f5ff532eacb6872a141fd80f5e08b3c76db37080be99d01470398ba8b265aca583f87e325975332e36f05fa0e5d31ff1a40d38a43ed0af42b5f08f1c35a7e5bdc264bcc6f31f6d17c4b9c4304e0a45d6462dee400545d88ca375db23b9ee34b6dde275cc62f781cafd77250d7f8ee6a52d045f30819a6a91ea32a183b95f4707700d356bce74ffa8baf8f90f35a03d3784ab04551207984b9bcb0851cf55c1309c118b09b737200adab1a51bd1b0955477763af1e15c99f6371e667a16af5eda10cac715554409dc0da35d28e589348bce3b2bac5c750e661ee13b320f12fbd88b5e5cbb0cf5de2f682158e1daa63a728a950e0f0dea228fc0b4a1add56c9fe6df465e9baab33c67726f04655ee5815067806cada377b76213f24293e5e936370bfbf25107579798d2d845b9a38066f9c395c8c68bb1b09ef2a9414bed8cb7c9469d985fd4a5d104d68d543b69a69511b25f08306dd76fb7d435e9eae6add588a7308ec99712fea76c6432d8886691e913f065dfe10f0f43fc7fc9277ae567a7331ce68fa5700dbc09e0549fdc6c6c0da506588adb834cebcf45b467a0baa307d43bafe77bb02273978f045f8934880be368dd682564ae1949d93057aacd4a41aecac5a6a2204b43c8d022607eb32d8821e109d09d79a68294937508c1dd2c973902c30dd031ab19117b49a2c8813e6cf86ec2b39b801f24983fee0880d5e16a203f570e2bc15916294887a2a3bb474b21d8d214f0d857545e7868efd39b50f68d9f53db2beb79624783965ac1810cb7caa719d7d148e005d7ef361a38342b7df438267ecee4c6b6124dcd8a67843476c5b6f9bb1a5e7c3584007bf78a0b8da29f5246a337025efda02ec67565ab394a023d8365bb43870f98ba16c05b985e41c48d8321b212e6fea04dfc42d27bd549750abf8ce95471506656b67a6673427c55e8879d763fdc7d27ab7bcd670a21e28c7009065dc8bee2b98d59a21e680bbfbbbdaafd0ea928af59e80756e7b126bc753c141739432ac133e292db15555fc4fd680d16be5a070629a540795d861471c80b337eac5e0c63643e8fde8a923217526aaca335e27d7269a1b4d935b89cb94e2607d7469bbeabbbcbb579028ff68fb84ac4b4f937c20a7ae61916dc8b8989d5d8e5cdd9e9373f791286b6f04d0a6fac5f61e7082c17dc84e8d8f45d009f004243140ac9c39e947f80b4062b63879648e3d2a2b81454804d2a13d15b03e0c10d7eee3bc85f4e3ce50cad67ea9b00cd1edcfdfc3cd3b5d9e7201dfe0b68af44fbfd0870b1e83611b657ffe405205d22a8bb63e3b6f30f474ef1d16029f8e81d86fe55e5ef7dedff443a31c8d8adfa8a6b52a84e60b5dbf27ae5929bc225a4d21006804e8751e0513c0b15ad5e1735779f581b5ce0eec166e4bc4d1818c046f7d416789cdab00424795f5207ed665867149f90ffd47d7fce47716cd903876217ee3b41daf7f46481e829300fe72cff82e937bf432c7a440d0f7861a4a0e2814b98ed9d542a062ba72db8dfad6df6aac92847d7af65f0d3edb9d0ee3e1cf6f50f6087137538eaf32c9f8c0fa7346eb7331d3579893e7db052e502277029c22782408bda3a81e9cbe96f5f7aa2b95a2791a7f62b5443b7e78f3e15cbd384afb70247dd8c933799cbbebd3febc2419015fb8f583f5f3552c9c9cec7ec7ad45178e2760f457f0299b726f2914af7317b9db583f91bfa1bf4ecb5eaa6f80485d54df0e10a13eec06afb34f639b8604d35bb26a5847cb8694c4a6b8bb301638616cc5914532bc74d3d5d93d1b85ee6af171b078a0bf575357fab069515f8b6517ac2456c3c511985d5486d728190251f5b339da0309b9904dd723e67fde48f2c0e228fcc0b86c1f3125455e9c70f18512b4d93e2dbf4dec73e834f37022a7c3eedda28bc94fa0bf6df2cb4e86ac034df7f07a5d2d9ffec3c0f636f63b9b37aa455ef2492960a84e98ffbb3e45ea3e19d3e0d7a17fa518eab0d47d46e5d1852148e2f3fbe86f7e48da7205ed8225e733d59eddda28e9c5f44ec553ef34aba46260753d702b45df3a54a99b5fb2204e63f5a3d474240f9e3f2d721f093200ce8a3aafddc85520c53687b12ea6d4d5a11dfb124480e562b84f855be3864aaf0b8ee15ccf0eb525799763e40bd0d2deb3ff9e3c4de4cea390e59e044997147386b146bb78c15ea53fbf64df0a2640aca9a0b63b98c67e4030afc90b7fd39427085af97f41eb6857692484947b25b8a30c1343ce845331a3e71eade0902d1d0c2815f0aabe3294a90b9c1775b9731306eb51ce72438ac06c256bc393c03d7616811c9eeafb8f5f3f749d15e81bc4808d74e508bfab2d753a647b5e5406ed65185de37bb47da86687560c14c658c57a7a21c962acbd59088f6efbc4f020b1508a90957824d1b2cf2375e63c9ba706a5d6953278cb16993d58912391d87d007ef3eed9660862271cb72bee73d4a378bb7a2423640b8162c56d1813be3832ce33b850bfb26c088c00a1d85fc42ebf98040fe3239cf20df17c26a56295f33f14cf73cc657bee42e7585752ad1586f73f786d67220b10a9579121e5803e69903106fcbe7478ea70347818a25e175dd10c40ea100de7333b00304b725b72789e337a36b6a6851fe078b42a0b989d5c0102f7c0c85c9026e4ec654fea4d3e2c290585d2782ca45b58841105d3ac763e146aad12f841c7eb34f8f2b96430045b8fe8f3ed7dfc64e83fbe50883989c21a44990e283f297830789ce489eef02daf9b42824ae230e1ec47550031ecda72fdb779cc4c18b64c2c24bb498e2a88c2b8da85c04e2b1392978a93b7c33026032bfbe4b177766cd0e6fbf7d0bb1508c94fc9b6583a6b7f326d1e5a671ad99b4cd52e658e0854c66971374e54048512133100d91fed6c9b1e9ca0f9529b4da05943b57dfb47e33a7cb2253c4bcd8f139bc14ad09d1f7b1c66fee6938d4216fb96d99a70d03a423b0074c70ae3007830bad99f2559f48c18c5dcf954354fff0673ba436367b2cb81cdbd0d41e907ad250a677abe49f3a54bb16fe6e12a23a1ee4d1829faea97bd9a1e207ec7afe95cb33afe7b673a70689ca8ca4acfa5036b9169d8bb1e2633bbc6dc269a39e07f375c191823b063bbbce5f6b88865ba100f2d9db0625efebe4c746c82514739dfa0d828a575cb171cbe79bfc5e6bc449382ccbc6bd3b3bd4fa5b3bc3de7a8913a5601f4370ebf09c6e709f3704782e88454c88a41b52774a471809c4bfe592b83d5b045c4bb54fd52f1f96dcd9b896a03612e62a03da798d5cfeb75a98a44ad2b3ef79189046bdf22a61629e6af583cc5a0369c353282a393c67e4639ce7c296bf4a9432dcf8a2296c4de608434b4abd30a0ac98490583fed4fe7ea6096897462ae86961257316dce1b9fb14938bb96fc1927c057e038912ca3a8645c6e823bf3b7f46fb2e1dcbcd001916e88f6c95320308763db5dd6bd42be04b9e4ad65147775978dae738ccb0f42c94c2761bbb955a7a4b61c2fa63685985077997d554bc758d070417d18048c5e0fc8e76854b046bbb656e5dd68affc3f8a2c407b8b9adb61cf7a09b7a63fd4f84d145cae14348d1149b6caa994b948200f25af186ddeadc69a3b10f9dc6750928e03702b7fafa2ffc3ed168583996c74eb1afb44de9b263a639c6192cc1ddfbd4c0c3c73642244646c5ce3476ae3cab9ba30ec96e7bf9e184b554b2aa4103cfdabbf7039f07edf07b5ba012d2fd59b628b41c18ee65411637b26190b53f681048b7e5a27ce8ed805eacde29a796fb4c7054b8f1492bca46b2246adaea241228bf649d100a898cad74c1ea17ff5b31b564d6c3265de5e5de95e19f186b6974a7b6982b46b44d4fc42c0ec0ba458a16c0582be34d888c226e3264754f796d6bbc9887e9b5efb6d6ebd6d9df4cca663a3d6012921a2401d0a3be2f75d695a4554ae35cc42128f18d8fa99c97979d9b7daff4084361c2b44b178ae6ebf15d9d6d78d06a352a567af1a860bfd84ca941d3c8790f3a42c00ea2a1ae2e6a57b3daf2614af499c34da9f67251dbd27388b6895e906999ecf89e6f343dc9f400fc7327282b0c4eee8e6af5c05584ce03a33a5e8db7c803928b848d45730d3d377c514892ec519ecd243dbc87c49369586916d41d8186e793e32eb744c08d6b1b5d2529956a493359ce8ec4ee65a267e7036cf09aa9e42f4cd0aaae15ff0f1099114d01b207c3f5d595f279806b0e11989ff15a346ec16ac53d1c9ce67111aef5355c07c577cf7adbbc56b37bf8485928a690bcbf451af4b4628d1acefabced4a008b1db4df166b6bff6d9d74eb898facdd0aa0b8f8a2306c338f4b94daeca1761d74eab89e8b1e3673d46f824e368d7535693b704ede92d36172f82635aedfb940e977874c980d4067f7a4900c2a2b9905effbb6cf8491d0d1374df52f4fc2a984f7965cd1566e6290296572f44bffa86ee4685d5634f0582ffb7c26e1a86adfc92b589c7758f94ae3ced70eccc5ca42ed0000139df8f1798efb2acbc2506d87710316a3bcf6e6d205f61d1bba9323e5e81d8551f127bf945925636659a45b58f9349ffbf847ae84a46701a60115f61552a8760633df250b6d51c79faede5d65ef20dcfbcf96ac13c4649e9a1760552e0e6b7d623c91d07dd2537a1c1ec1e92e89ca7340aaad1a24bda35b0c2136e988d7c8bc3f897e680b107da7e7caa86c61097e8e612a3d74906b91805a5f0992b4a85d88437df6b46ddb7a760cf909b380c05f554458515d889aab93e5554d0777c7242a684f3a1df25dea9fb6f87e24781dbcd316ecf95ad489a42c30fe8d13ac2806f9fdf387212984ed9d59643dc20efbdf345c1aaf7625dfe1469e28f09edff750c0fdd447a1ced28b08d4b644316ee43f21fa4f9a32d2291d08a815a6c5f701edbddf4a3649f0416a2815c576bf2d6eb340da1252bd016ef53ae0a92f0f499e5e73653c1eb5e39fda6a2134f2a577e4595db09760cd37b2c8cc0f921019e6aa5f5c680ef5474e2919f8666fa80d5277162819c28976cfa1635de4521d2eaa1db0a46b400d92f1fcf1206b94cfcc002af29deb63f3a3b3d5ec8d5dd3305eeb015b672e24394fa07003554207e0b2393d026b892c193cc83b874b53624a46b803858d43a36ff434ee10df23a0cef591f1b5c38494a33eaa33fd55b03e4d5b99ccc7b52771871fc55eed59d3529fd30addbefc13765fc9fa2586c1d9bb16a26602ad820d35247755d09141f33d2b8b01c1a243ef756ebd0968a98e5498a0a497c3468089498110df836c04e2cfedcbe9d21faacf422432dc4f92dc89b01f5bd3173a0760fa1b8ed13b250746e54a3dba1aada4012dd3d6ad55922c42af33426bbc90bf6d80fad0f5137c7f63251f2fd4575e0d2859542c76d6fa026f0f0a933723ea5ae625199926ba0df789137015abef716af965f91fd7b581d5f9657dee73a553e73b98c6d4b0a3be7fbe50089137152241e7e0f7ef7f9d5fac5022759e5105f69e0fd6961b26ff1edbcf243ede1e5ce5da8ff67f3dd22d111a3050ba7de48a97db4d3dcfe2dc01d1609f9c4c9be270ecf5f364eee9e2063f7e55a5a090c02d88cddbc189aade12af2d35792d7ef830929072ba0bc407173169f3e029193e4347062552bf7f62453d137394c1392c9cbdc3e1183d5aebc0248315294f9eb7a910dc0c2bba60f6c6faf4c282fafb53301c668a4d8a1a6ecaadcb9f3841e70a1715ee76e5796f18a5770b9a24b372f0535f2d74bfae44c486f02b258ccf221c41b4427e64e0a1305a23e594eaf3620d82828754ad8cb35aa625ebfdf62e25b75e8a42de08b4d456f3d8b258fdf97119612380c689c2d809e818200a647925078f310247d6bb2c5a50f6759c1cb5362a46bdbafda56960c0a83e341a6e3718482264937c3691fdb1bcb1ba7fa6efc2b9a917c025321cc84fd2381d16f0e4dbb5b4ae599e18318330e4fa01580ede656b0c150839db801409882ab41b9f0f9eaf6683b14a3bee0b671a8cc44c2866e9017758565a003a90a075bf2213c2209003c0ff10e75a0b6ac91ab2d1e5378de863306c9a7b8a92bb7d46d775cd4975685b748373185c140c5859b81fcf9dd89927da59cec468496784055c07afd3c8173825c7a8c44ec079e834becd899668a07e636c2ac067d97d5f97ebc780fe8a6e43eae11f4b290a424fcd15344a49af90da9b2468d691ce77242397cbef0147ebf7d20ce50112a5082da9b6a01599a10658ed5118b01c513f070e53084a0333fe5749d063cc29ea3a8fd9fa3ddefe1c276347fb5f01fc34cf54239abed84daa499b77f90bd2798c35a7d5cffb4344a680d40448578e460cb4280e316a822bf32f00e8771a86da876c7691c4c29c54713f42f973388231e8cc374bde2939fcd67b81b319db63d1f7030b812a0ee8f5978aeb17b9d582aa55663c2561e8347ea4354f557ef850f9ef81a22504d764b41ec463dade52a0a5b1b2f1256c84c0cabeac1fa60ab46486022329aeb0503659e65a1bb1887c2c7125b8767dca2041e007376ff27a05714c44b18507b0127f5a42420706eb55085daee7eb5bfd857a5727bbc6ca9e5707fa6af03496a17f94584b910ab98b8d98ece35dc4759f9ec7af24c645a7b947a2262c68eaa651166a8025ed19eb6a6041c91e07d813a8176e21100478acddff7faee991c969cda76bbb5da25a7af827e9948db23255d994f3605044cf63addf93835ee916a93df6df5330bf9f9f5b11df9198e0fb653627b07d360dca6782102d1515e6a1a6226fdfa6f64371ba0b1fb2dee1815406753231b85a7b02190bf2b5355e82d84a8123d6ec14688c8c45a7b6bd0f6d223bbbc1da5ddd31847a98e218287edf62bbe23343bbe5f8c0f90028b2e311bf5069b46fd37a9d9c9c6adf4d6777d4f1b6f172846b64e172553a0299e904855514bf2e213c308589785c8337bb983cbe603010d2d35e933f470c4d7e356d872017c2cef0e4507b7ba85fd97d02d1278c2a42bb19b30e4d9d042d56d2d59433388fac714e8b4f1eb3c7377012dd373413d74ca61a03ff0c962d2596f31c53d6efe40bfc32ef0bb7675eadfd886bcd3912640d1c2477ab4dd16e85b92ae74ef8a3f0ee43ca9432d975147cc285856ee5c599ba9acd7666f1d94265f3a7c39dca9d7e0632ccfdad05ad56ccbdc159f524b015a62bc9cf665f02a9ddf4591057b5ebc44dba6e3fbfd13a3d8d0949ecd4820ff7bdc4b96e93f5c26ab20651f6d3364ca4329a4667c766b1828a7d01dd749707eecdd68ab9d19f554015c1b93581fa5f1c70405363c52585bbaf7ef23dd7e56933c59930b1cb591f26387fa5267a381d980da39c3226de0b436e2b244bed3e12c6c0d18c0627afebc1b97689e2220aade86f468675639c282425179eafaecb85f9333f94e5eadbe61ffa6a10257c7f4da5fbd7b39f44ff14005982850a7cf35d05d148b2f446c494472b6648faf61bcee6db44a10f7e90d605e6ea226dd1702751e0ae802bb76d165b70c662bb1a614e64fdfbdd5cdf471e74fb9fa4dfe754617c58dd3adc46c7a554bc411fee2eaaeb694bcdcc7733d1e91cff100021a7ac4051f910c428cc42772e8b913ccf38c042797710a013f091e509c74afb671766da0fefcc2eebd3bbfafb132a02c090e8904c425fa636025cefe4319797e53a87cf6907304905c17eeb6caef5a0403ef0b0443185daf0c126ee55dffc7dfa8a9718ced03677dfd8ff533308431ed96b0cd78231ac28f1dcf8f5af8ab81acfdf0eb0f08b6440e2e2cc8244eedad04077cf40d2c52f1b21bb65445028e90bc100ace77e733337774d03a5a47b5a6a7fa8dc00a10b7fb52e55384912d9c116966591318191f89558feab9461659fc462d9bc4339a0d878a62d299432d7b41975f7dc1e0bd658b68afce3675604f602299213e6c5f01a3f444d9cdb36cb3ab4e0d76ee2f05b1d11c65ef6be13ae1002aeca25254ef37f6dc6cb8d140ade9df00967ee9c94145e3d99ae6361130eac6c84494941a57f3a2d1dd7c6c2a74a785b339802c2f16ba398c8b25f15dfa0d11232f09d1867a70002cf04dbd97e341c706a6bddbe5d5ed8f777314ddf67eaf842832a503f3c696c83248b92d4b5a64ae26a42a71c0545000263719355e935dc75d53045a327142d7dbdd6f7b659e73b38f7a57c3568b6f5d5dd35216c00b11f10952a3c6534f5cd43bc10102c786d0668bd7df7e428ba11f6db714e48e9694c66223028ce3f1a3e578fa62b176e166338d47f99285bdf1bc1d6c5588d6c55b04964dd3df4e088270f10f7ca813b82d34255bb35272d487af39d304b3012dfcd69feb710a
def h2 : Nat := 0x10188eebe20c190b8c591b4297f38f9d34852972e538a3a935733a39bda18eccbf8985cc5c8db4c96c1db26458d8ff41d5eaaf0dd99587e10b8edec0306ccd14685631416f653b7b6e473c8a36a6996407e5528a39489ae38e261aebf6b9d43c7dc7eaf1007043e46ee6a70b8c40635d959569f1c4de309963600156427fdcfca2b5f2c97c13e9366f729bc9f6e59c8e49889a9dd8a92ef795c87c5e788791093192003ee87fb1e643ce2db2baf19c92bf10ddc836ade7159e286b31fa8b4f52cdf9079fa3ce44c2943ec98061e0b7ba52095daaa31dc4fe38d689485fc27e61e0ce7f6be90e3a55cd2f56c74e017b6fa1fa7aee3ffbbe105c0f65724ba6d37edc46f7e3d5bbd6094c8f30ca15a853bb1e35e00c362b2a8705d8f75b3cdfcfe2b2fb069c6d24c089d8f6038d3cdb23ca5ac1a9008a9e96b0e3020080bdc3e647a8b40e3f71a2a682911fb170ff7817c4d881dbb3898223895e15015593399c6a4fb987528973958f2ce293d549113f146815f924c847c715a50a03a9ff5f8a63ad8054046ed04a5308e478e74cc7ab53713eeff443218316c32281c2d56865ab47649bd514baa3a0bb14d5ed4e726634d39ffd074a6429083eadbd4d3217cf108481e31fe863a70909f72370692bec881eaa87faee37846572362143f4bb0eaa511039ce6c3923cf3f6965b063cee53931e1af06a6af4ecbd2c68d7eb72a9b0f5ab251f62c06285c286d9b136a1e28494ce9bb36527023264bbe81e5d7d5932bf6eadc09f65d89d8c99b0f2a69e9680291e56520e16f4d7d535a59ff1c88445079aebc937ba8d008b24705f9f5972a2ec4a02d2595a9d6a520172ffd76e8dc700dcc1c6aba46fa4055bba1a82ad81780816fe08cc2d45df66fb0b9654d6905c2738ae9cb2dc924400ab5035914539a4f64bf7aad89f3236dd7da06542171f5354d169f2be0ab7ed9d90e80b517569fcc9ee3cf5d67f514a9079afafcd6b0cdbaaf7a3e5ce5e89baafecf43c2d0dd075bce96a7750f846352d602fb8704f9b575f7fc1b64239e851f86f96f3caf534ba6480e2d9c9cc4deba0ce4f63b7fb7a214d597e22367e19c35b6fb74e49b3886cede0c7382608d8e7e025a986f91965679bdacc3530a8243aab68df3cb1d4e40fb4d42d431842446590bf1b54f738fb0a1aae9e806cccd059a108669b050f5f3553e9239e5dcb0835976cdbc021e83cfebade0ce13b38740e4c2924855e1705ad83c6043e7fbf07a3608544fc0672969e2417694fbdebacdd03b105cf1020b178498edf16d8582a7d579f380f5bd2c0c2dd954f24ca72ac317f9f196d429d9b745995391475900b96bb6c9f78b821d8928c844875dc97fed24c5ba08f2e1d15ce72573faf5044b8a5003797116dbbd78cc6a68544944e97ce57108e05807cdadf9e8885ed4a115b5e025103e3352b4d947416c7dd332e85682aa4ed3016716d3ec95419157696c5f5f05e93dfcd4dc692d4dcd59bcedacbe209cacc9463441f0dc4099755632ea8e660fedc9c737c30736e94dc5e2f7428c6cc2a58bdf18ba71d2d0c2e0e00cd5681f18a84a7ad64749bfd8c9ca14f66f0c5eb84134cb74bb97c44fe30ea31208f758962fd24e71b5d469151028311538ca37ad166457e7982b887338502d7279136d51714802f92138625cfdfc077ed1a55fba751201db007778f9b43fdf51fe2cf2f0a827e36aec57dde8428f072302d8f5d9274f07dbd8c1c77bdc777b17d15e376e12117d1bac366600379cf3dcaaf55096964b62c688460e13581037764330796534e80529f360e453be7e09b8ae204e845b8c0b49cca1931bf0c8244f8371da0947da4f1c36f78f5c332f05528d4bc52130bc6333ae1579b5a406e522a709a1a318bed5bdbcc3de55cce3b42528887a1df6dd56602e7fabb1d98f41ae9c7f32b5e93703d7ec81821f1576f58590a6d67c0b4265af71eb5f59887bd1e0f3073c1e8dd1e79389749e1ba6ff1eb718a2e25e0c2f26cf40bddca81c03eb3b9c9cd58dbc994f009410bda926c491ee624f74d58ff0cf95a3b679f8829c014b4b6ba9d4c4e32d240f28d4ed395c1558075be9de880af662159f7e161f81bd65af76aaeba35c489ad6babc17a4139474dd0051cf6edf692924310a09c47f6a230949086c5b330ca8f8914aa28db3d9d09c09285027c0e12eafef79031cd723d311b53507c129863cef490f5e2f1f4ef7698216f69d15ef7abaf6086b71bfb70204b9dd0e284adf806b68abdba574cf237672b64593ec5b5082be9a3eabf63698ca410c3a5d9cb0bebd1e8eb7020b61f9f38821542e4b3dd887d2e92eb9909fbbcabc30d9023928eae665285044f30bab6e62a92be78114e384233c23e6219c494c18d9ac5a2ca7f9951068eaa915c30ce471dbc6a74088a64f4a14b4d915430f2671f95636cd9ff67fe5977eb4b3ece6f9503547f51de73c62f6d80ba7c9376e5be895abdf60a66abefc1ebf89c7399ab3ec5c075a3594f108b6dd7c18c38db4f3965abd2950dd5ae3076fcd7c5a32fa50483c86d3dd240e119633435ba44d24c8a4d3741465df3cdf1f66280d34d652a088bb371c572746bf149a999f4fecffbef4b4e896517f93babe40f675f5e3007c8e26e3810401b9591cb94682a1368663f7c5ba65257c9ae9a889f8a1742af414939db97219a232108f8f2e8a6e527797796ef3b0e2ac59a45d4a12d5965897923b9e0e4feb0330ac8d076263391ddda21fbb7db4c9c7b54d21570b32800faf554b4ab232f2cf5ecee1e02c53f91bfd6aa4da23abe1f6e52a24ca7245eb906c0ec3283533eef17b99676e742e887f4d1c9b2732665e649e1f2f12165992631314633d64cecc7d7f30eb8dde6750525bb1b1c875eabe94554d781cffb9c22a72749f5e2f4a954a22cf530ce80ec98bf34b1499d73623aab8ae181656a628e670b57c190246021dd189bba0ba766285d017942a687e5fcb4871e9fd7e19366a2ddd3096819218b03995b79900964549e76a5c5a57e3f1ba5bebdb654d394ab336a642dbfc0984d562d94331a0120b8738a6c9623ced26d7981f1aa663ddc02cfb5e7581ffd5c4e75766c854b2e2bb760580a99153b67ae8c80438bbfc6caf290ea33284cf2c446e81677ddcfd6fff02348fac51bb671c27263baddb856cb12757f7bf594c23ce95c5a3253ef1a1e7cdf9d9940bdeca943e570dac0c4290f1382e005e1accad1340a361db29d12077623919492112096fe401a67099e15c178b5a8818133af417d98fbf1c40572136eb7a1cf85700fd262e02ffc11c5faf096064cfad0d62a07c743785bda6a8c9bee5de5dba0c47695366d116f14a8a0e15623baec00091982f6bc862fedcc4fd41cc698bb048916c6f979dfb3a20679bd1a23bece810b133fde7ad92b69867885521a0812109f15cc9b33252d57d3c7ba3438639a767d59c4ccf55af37133fe01e35c089833470dc58024d8a8eff500dc5b28ce167e06e599f9efb67010ffee29a0709d37047e2cf6d8da209f05646d3b46b75aa1054ba1a6b3dc4b3c02d2d2d2919ce77f32b95d36793a44d029b84ab71d4db579078b7cd3a58497630331fd1c88452907303f204fc41bc22db5be9581adf0e4e447607be3a9ef95ded56e2feaa73a3055c8157e67154ad7afdcd22b4b3672d4ffd6f7cf5533793c105291700383a63bfa10ccdd1f96a1c3790fffb83f4143ac90b2fc3361cd4081d6f63d323a36b8584a057e98cb58b4fde29ba0b141d1fde4850232fb7f1dce5c4673675ac441f2892ea6759c0d954e10f7a73c4e6ace7d3a544eb8c36ae5ede8e118a0e62b3b9450728768a6313e244c45de280ee8a0832506c131a4d7f63deac95e6d8001d8768304830891f4c28b0b3de35807bc986339fe88b155a7d03ad4f25ae51f1a631dc43e571d285860197e3f4c47c60d88db16f18bcb29d94d72c3b5a9104f8282be829ec851457ebf71614fd4f42fd44c027b1cf924a4b407778813c4f7912c96f6aeec8e46a8a50fb820446419305dd5ab8017e23d2970b514c06a482a576fc8538e97ed6a1e9622a986259ed5ff40251d0ff6a99d44f0f7036576971f1960cd71d480c1734febbce4a75c724c9ac0765c5b2d31557a137bc9d8d1113ed04cff836e30ffec040a82afb15315b659bf8a75be3f7fc3c7811d57e1d77eaaa44f0590c7c1b7ebfb5555f97e5b496b90a07daca39db77fb97be3118662ff6626386e8c718ab83f66190b3dbc18f72e881ef4a4dc360f10cab79afc8691962439c21741fb97e7d804983b5920b3b5b8581e324e9b30b65084899bab0fcc8388394b7e13e85300eb8a4702958a87bca78d091de02757a894377d44ad9b07243777a01531887254fa63b7cab5323adf217884639a291dab1150a7434db035a86d692f1912290184ec5a17e4a0b7b2cc4d5c9b79ed67a894c44cb3a1461a24573dc5899c01ac363495620ce7eefc6e1f19cb07c22562e58a53984a459a7c7699280d590813ef0aa6b48af939739890071707431918b91e9a6208c3e7530d0ff395a907d7d3ecbeff57f40a9695d35be869a5d4a427eee548d410019a171e2b8e6b7b277736b025ec8288b874b8535098adc6f4a5c15f22fd629a63fda953552d7f3d70bd0df438b40a0909cc047248097f8dd6b32d495a98f76042ae0719ac9266f148a733ad8398be32a98444c12dea9661c835ed3d4a306acc2e048718b1beaa93bf084f7ddc876f308d39a0c8d35264ab4497e0af1161034fe390c8bba8493edb587d328df06b97d9dafcb06d9e8cb27121d5fb38fb5c152133586e214df704db07202b887991e4485a50106bf3c199b286e43bb8564b26c63d14836348b9585d295e67d8e535472cf93228c810249485659b44b2fff1622a7894c5c2956fab293a97bbfd9d9e3656b1512ff221ef16f9a138b5baa1d56c2e8563eef3e905202d7efdf11e337ec171c4fd13d3f8c5912ab7a0b75a4168ff283c5ac7b3d58f98d7da442a54fbb688db9ab7509c8ede61c0e483a5cd02bbf66209fbe47b56a356bd00d4305f303de5b7d539baffa48a0b5466b1f9aa3496131e2c496d67d32065256403d2d0fb8c717f8f1b332fa7b49e707f6bfe02d5445bcbef787f373410ae6998a9cece76d74ab7366d04cd21d1eb4b692b664e0d4288cd5046a88c724ea04e7f99108d999c8c3f00dec83106e52f579e3897cdba2b8c31ad5e828f59cd6a8c71fbfdea11056568b7d4b698e539604b95c4ce87ff102451c2333e2b52bef1ba0e025db55c28252c64e3373e0f31b155c8f63db01387f6ca3469446bc36ab1433815ab170268c66391c2b215cbeb5be8adc5af0e23b456753198566997c7ad4758517282cecab14af74aa1178989f73e1dab5d8dbe68be8b77b341c7574c6ba9f4adfabb91092cd8483523ae2ed97b9f2a0d75e55c3f150765649a318f8213fa8a02d49a9aeaec2724ca0e3c6b233c5b1f2e7e7b38d45c124ff54e2fab9b487827d5039a2b23114d7ae190933b313faaa89ba05a4f5e03529e579f0a7ef76e586b3d25062db310945ebb6bb815421414d8f9068494e4e63052ab9182dd1adb79c129336c9c47a18165aac0a316ef82155542f8b7e13b41f332b57ba90531e98d7fb3e8b66517464cc82f81a1bddd0498d5d92b1639aabe37e1d3fafb07d94e21e095898cff115cfd9dcb683a14a5215bf7b7a87a8575d225152bd4675522db3be4b3862ebccad5b20a5ba1fa087956ee734ceae809ee24698ef7d69c95e754bb4ff4a002b213c1d7866fbdace00b91fe75c5738c46ed6c85496f72a96d9c0f57dcf815b20e2de07e69da2b278090b14e19408fb3b8a8e49d81538e7a861dc923813ed2c5e62c5e0208337e7af3e39be0d1bcdb9524ac00fe8cf159bcf886f60db4d4fc143a9052cba613833e7c2f4980584c8cab92d25b25688d49ae16e520f3e7d34035722d8c99c9a22b6cb205733731aebda19d1caef0ab4da5b4dffaf03c5261f8a4296be18cc698c2dadedbb3fc4cfec0d49ce93ab481be640f6d7d71d77968a92603cc572db6276135e79856635e518c9f29743f9352f21a33ecfa295c711c377689541e813ff19a18befca96c14912fa0b834cd900b740bcf55159e3f73bd972e18b345f55e60441c7a76cdc337ec0fc019c7eefee170367ea066c1fac6b3a6c16e35c62bb2e98132b28fdb9f998ed5c50b0c303c6d5ffd771363c157afd6ca22d97dbcc4a1772a2895a734ef04fbb10ebd3688e1a9f60e0a565fe56a45819ab9e11d86a3ff7479ac7bbab363e0419d197e818cb9d5b2413f1d47c5c982825c868dec69c1308cff7d887e8536318aae16e3f8f063e1ea7bd0a4f5cc170207c1a9c449a982facce5677191fc1a123ccbe822c09eee673a0ee139c814711f74a7b6f8fbac6529e15f9e2602bdec32893416e2e9819858f2651dd2bceaa9e6f8774433ac951b34d7d56592f94e7d53257294896e93d1c174a50ff2b6d7f682560337d31a21684ad0cc4db63cdcb2868dbbedff6c8f79bb790c0192836cc75ed2ce185fa5607d9f2e8dccfb676be3a2bd634185e96432c7004566efe8bd042405020122d0176ca655578eee3e41297066245e6305a72c6ab283320450c5bf35f8d588c9c2ed257f2b2e57e82b00a2bb90556d4f345357136d469d6b4b8b146da5be423a6100066842261281e5d67099759e57a8882dbc70680a8bed7e8c2cb49974c1251e393bc93ab550d20927836beecc68abca1815d4aa58dd55c2c8a930e891034201ba060452e80d1329faa8133668c9140881729b47ac5adf868e26d91455001155ce2f7c962dbc287c12e7467035d89b91be0556fb9fcd8bdfc3be540c2511c924fced54cfe9ab4f1c0a6b1907d548bd5ac0cab01caad63ae47f47630135929c82cdf5853d3e39e57d471ee09a205f4eb17e463eb3ae61cc0ec87690995e2063618a4c84df55d0dd7431f071128cc414b0b6688610b7cca76e7f3f5756a0b879a1dbf1ab5f28ec1454fafd7f3f1a73b268f1ab113f88b2ac227c726d078e1924aa1440875099f506ec510a101d01f4345d703bd03cff430b278e7c18b4b0287060fd45d2d097efa11dd0de0a306943ae1235435544935a146c0a0853d0ef93f6a99497817a40efaccce3fcf47e8c380fefb3a9cc0b3b243c0af8af0634ad2971a149f91567a6d2e85dfa69fd034d8db3809aeee8c22687c027731395f8807fa767249b9de135196053e3f6ffa2c27b04df895d5d248df0de03e6805f8aeefde899cf5102910239ba7d603df0a2e38bbf1e830b02328f7b674c9b010433fc7a39924bccbc694f21c27d518c7fd62dffc5b6dd0c024563302c36bf12dab75704bcb758522321ce42caad6262705ec6f6675640270521254a905143b85b52b12b13019714cd8a0667d4e5544fc4e75eef7da643e909a28ba020bd38cb3b0d8cbd9350e492864641a040330ea105c5f44620c9692dfe510ca2be746dc47e1f3291ecbbc2f86e807e615264c325dc105902aef5289fc92e529b3c16b1f051c09076c91e32d09cd849a6f1773380bbd8bf783695c7e6b174f6271fdf811ccb8d06d03ee593d64825420ae277974b6aec307c3046fd9c4dcb44c8e4ab2cec30459d87177ba94685f6ed546eee33e18ccf1c74980cfea509a6445bd2bcc285deb719fe010f29ddc432a68352eef1427b47721ce7c89099f447fa4a0b9581dea8acc3cf9679d975e2e5a95c79bf84f7c1c377296c42f32e48e6bb25f667bdd9708140777919b194bbe742d4a10c557556b19116eee47297aef7df9baa2a065923f36e845a8244b38b171043109da10412d0167316fc06a7ad88ff4727a0615ff59e1d147df88d49603721ee6975419717a7f4ac6c9b8cec23b18d268f6c3a382e36caa0da1d7aa4c46440db4167e8b2791b77b7d08f33ba782f5b66c1f1ef66bc4ad1eeca40083f86e67e45fabbf8e76614edce8a1cc877b760840084bf9553d3e89daf1e96ff3fed4a44a280921042f1cbcdf3a26a7be5c759bdee3c7e6e853d9ba610f56aa177003f69722bb6c441cf5195a9b9ba6085658c9bb7cbcd8514258ce46c1f9bf166ba6ecce52c44109f6c01f550b38eb11dcab028a04565c4de5bcc935859c6aaf6e9e13d27a38cced3517e65874fa5b548842a912f5d64b6205ab394df22bd0bcb560404e7c13bb32ce5c0824a595b8e07a6d5397146f301aa5afa5004773798099851a3dfb0f99bbc0d2f0267b4fc1448e9b2dc91eb5e35e7759b7f6dd90b18f2b7f6a70d83a6e86ab5c1459ad9e6e4aed12b03f5db224943f3714221f6b54189caf8e8e619d17291518f1dca8f1613885e03accdaab2dfa4f3ad2f1cd766c91a8f511810d09532fe26c7a81ff4fe71ee070feb1179cc975cf62da463c030ed7984e2160c84c9503017c4cc878bea731c64c82e5e2e41057cbe50c32a69dd6dd500f9001b89e4004c1ecedc846f1ff917c0da03038053d3648d41bd33898c1c435ccd6e8886c2143fa4d7deccd040f3b2ba59f264ce1cc70f293b4526557abf443c5bc50fc00a1a9fa8a3c4b21fdadf53fbb79800a930dea2704a14a727377dec17798edf245db115ba5e6c7ecfdc3adef1c8ad417182b95c4976bf7b56ddf37da8fdad7d287e1cd96efa6ea46d8bbe800d6ecd5d1b58b2b7d5f99bbc2b855b0834303bc6a5eca08c5dd83db4e59a7b6cad56568f5757f3140f6ae82c3dfbf24f75ce7f0692d80ccd9c3ba93804b33db70e69a8e37e6f599288297f3a735abc30a0176a38cb73c2b44eac3d891ae57143f93d06340ccdf46a72c9802dc4d40c1c9023f22524ba8a55aa296988dc80bef00e78d0b5c92cba5cd174e19658367ce3686aae2c24badb24190b2097b054a21c0b253d28d9c2d1501361e00a1a28ac09d33c88f70a841406a84f1a3f3777d4b76d880d0d4b25bfe4c56dbd17ad7591f0f0641ab6678a98afc89d511fe45dd81c268b45c4fd54ed30b8a627c6134e6cc5fb53abb400a9a3204603a6f68011afb2131960c7f9445347a22e4eafda99fa8b4e52fb3f04e8b5c1ec95fb2c0a8316cba79cad365bdc79b8838fa460fc88fae96c86188f7a4953466d4f38ea570a2f1c1f188a1968af2f3ee9f37de5c125bf927f54a78b20cfbe5a3c00281a13f14692f5aabf082e57ae30aa454477913207a06d7e6c3d2dab09f33753b0fcf35bb4ba55f49e5e18db4753bf63c5ca3e2ea729e31bccc1c1e203330913f73584f43cfa8e89d3044cb3cd715c894bb19089e616b30a6315df6a7c147b05b2409db4341e8c9a16490b229ce5381c02527f658ea3fc62d4dd777eabb640e52df19c3d33bdb1462972dac65a479acb60d515243c1329d8e860f1e646ccce855bfae8a1d86b9ed2eb21a1c59a5d007db094e2ba29dc1a211662200be358d66e5d539bcfe778469ee2e88b5a26700aea47f7373778141372d8185f0c340e6d8d300defe3dfad2ee17acbc92a960751bc7a7af477eb7d17748a991cfb0e927c74686241f7f4ac2f78679afbe716764da11d350acabc7a5dfe5a491f434ce7a56ae7aacab18a1c4c750a9be50a75b0a65817355966318ef3fda24c923a488267a8e0a52e5faf60aaa18bcd40c3276c35ccd415842d9d08f28569559724006b4ac6ece990081295b712151af02cba8fb887523fd2e4d509b8db2eae97017763d815d161f20a12313f82e8619bbae1b437187ebeb80488a6583e68cb1c719e97d21f5509ad2556858c9bc31c7babce8ec5f024859109c274b9d04b78e361a2069e0f82d3379e07b75cacd2456e7ef8b12451e13c6a07ac15725d528133e447cd3037b4d472093fc7e87f6339fc5b3c375f0a2164535d61a9aac0eda4da0128b826b1f96ef98d74dca8d8b22b19ff4d36779f6bebd01c2621cae480f0a785d6d033fa94fced4cf5b2413a8ef98e012af8551525dea9ba841eb6ab278af4ca106d2d3e4806197f7ef07da6fd1cad61a543b53905483f57eccf9e5f3c5f4f21b6124260de9858c6e4e7f833ac70ae897cee3e93c6e1ead5f1a4075553410240834ab3f8e7bf61dc30455de6ac5ce44f6fb13ebb011ad1b76fc5d0b23df1d3caddbcad3f3f47e1828e2db6741eca6df10037db15f26384616f7ac9f5b178f2b81256e0911d461a68a3beadc628a7df78a87f951ecafd9f4b84113bae542dc298927a7bae0c497b9c1e0a44219c710dcca8137d705089849e92bd84e55d80c1f28f833464334c4da42470a225ee81d67d50333a04705f3c6bb5cb3ac9d2ff004b1e541eec15d42144c0acc11c77ad94e47d38fd241106d23068df77fc8073bc61d4f10423a8bb9c072031f5737d66d5a084fe2f62aee9ddd65d7f783bd16126ab9058b74e755ddbe762516ee250430266629843dc896fe6e558fc38bef2f4b90bf2c644f4e5cf399c58be846522a6f513d220365b9543b4905b02ffc810aec41cf120d4bc3c040852e918cc25eeffba50183116e9fb99d0c53bc0c0b019370138bbd6718dfdf672c4e8460baeadceee3f820199fdc088f3c7bd508836192cb6eb43b6804717effdce00607caf867e431834f7ae9ff64417880cf1e0f27b4d742252aecfa324d68a1463e27f020882acdd76a2469afbbea26b46300fd805871b53d2a048c1412db5216ff15a1589bcbf47be5c952e579085ce6b7966199d91fc592699cd7fa8991fa3835150c8485e4227984e3ebdeb6ccb9f75b2a6a134a970a38708a3d6e2f5726dfdf052075da73d2ee5efa8f9e6e33527cedb51a0e183ea2e365034da6ea7015d245e72ae7e84543efd7d880353a236b5611acca4f802b5e46fa1437e923f80fe5ca6d220428d5bc512aeb6a73fcf99f889adca0b63729fac2ff002aca0370efa0741d9dd28611afb6eb6fc41fd811aceee87e11e740af3493edade42f882d92c4ff5ebfd8e78c58bd9d3a561c7057618ae388a09a03041a02516eff3c762c5fd71b4d5f391a5f1bf47220c563ccadabdb15cab534d2d29ae62a9cea4b2e45b45ba9ed7be6a462c6efacccf2ef5e7ba0c6f51916e6e13e2be55c40478cff61e129f819a5a86186ddb21868eb79ef7e110595931a6c8a39dc1044136ba48843f5f40979535ca01f37fb2cf3842f50f0a90dbf6157085110c7b5c20372d5e5dd646105f48fef4867f8356ccd7d05a7285393a8f35fd1664d6077ca017db18d075a2f5087594f8b9b85403ead8227eb578df9a6ae55232e7d13f2b062bb29b64a309082d8e820f473f0d621cedf5be6cc6a8cdac02aabe639e044e8d168b8486e7c89ce85690b8f58fc7e236c277109f454d00abb403c2f9bc382e84281e0a017ae656d64d73f770d609a77f7c8fa7667050edf96280023b74f89b3988f645daf39f63578d77668917226ea6368acd0aff3d59757ec49473eab53d81d0983f9713b064d2e8406030521b548ba1a07cb05ff07273b66ea2b368f289b131e017c35cc0a6e4f5979e73715ca020ec27349b7f1d47878dab9e41904aec0fe4b938d32427cb397c15a687619bd98c75493a6dbc72f52d4a64be1d8961f135d58ea5348fb4dca9cb7fe115a29467280cd3a326868ea88549ef3a2f1bdef704f8620293fdc9d3334f2af2110f08d61dd39adf75e380924a123b3acf08052d7cbea7dcdf17edb1d2e80cc0c23159b7d399f748511fad4a0046972b5c5f77150ed7b4af4dfdce0f19c43c8b09ef978283f635ea66f820d06b3dfddab8696a0876e5236f096c98bf2e81718fa1500a31a2e66c17d86de1b43de1f9a0b6b997d38099e91ae65b8509ab2cb89813dce364743dda453f2def0a00bb14d5a1da70a20d4b2b01c7f01ce48a643a082e1a62bae72094b8ec28d583cf299f7be0a18540beeb61cf083a87b6f2023540d5bc1354489c3797b87b476e44ab000b112e9e986e7f6e935ca403913f2fd29da86d043e6c7122b9c1e890cb68f6097bd2ef3d90ef9d31eb06d8359e019c1ed936636c9f34c06ea7144e2f8a8f279495db67a165d7e918d8475acd140d677e886bb2b160206e039b6eed3be0b6fe41b809a74a09e18df1bfabc4af8f34e4d6b75d54c97f49bcf6f87036429bb1cf29748e28c5d98718e2a7845cbfa68de94dcad5993a7506d827a7617d6731d58146b0b8b1d02cd309f361cc790ee71a92712ad98572c182979386d4053dbae31733be0817f6dc7ef6d9115e3e1d3163d6b82cdd7a492ee10ce0e9df24b4a3da4904d706945f0381db773cc22b237901be23c24af51f7dfb696b4ab1adc41b8da6ba10f7ccab094f8e33c45563bac1694143ba071861bf591a42f19041faa5c9013adf84ff733b2a7d5f2de96c4238379dae7569cc927383c29d882f0852b1ee0089b479f42d638daa3c6c23eaab70411ef4155fec8d36c7e4cdcda0ec330c634f60d85bb25b47ca4ae40f415df43e0d2da9b2a65f041f9b4922ad849847ce96858c4d7801464f6484ee13b1b7fac8b93ea0c2865ef2d850b72305a6b936654093f1c056560997bc310e16cb086bd2d5a7b3ae3d29723a4663e5c4a0e127dd3f6edbaaba288bc6b20cbe433a568dec0fd8f13d39bf24ef4621be104787bc0c4d51af9bdedafde854b89f0c688007fd15b91f6814658527ad80601c3785cef9d9bf32108e2bc7150a1ebdf5c5344cef8022fe26e06a0c5f154c6f1f643c9d6b047b91a876352393b835983ef32dd830e47fd2afa5f408e91ce8a553260f963a90b308419e595d320ce1ed624acae011ff244af162089a2d9e037169f6be103919d6198e183115a7bdbee9b83e5dddd6cb4ef54de56d48b47ae0a5be909cc5e97d1244cfc4f229bc63336c6044bf6f00b6f8775d38913c32cd65c3c4774e09712196a0769d59a08feca32d228d87d09ef6df4725253660ac48a7262009497c930e857a13331b6f8c40e6946356bef285b654e0d6466c031fee994c690144e1bbe8570d93032dd991340f57c6fdcb07746d9dfccb70097f5c0b2901f829f913fe80354ee851b3146899ff1dccfbf5854e78f5d1d804c482420d43e1d62009cfaf50c667bcbab0bfd34b1cbf19fba7d383d69df4092cf29d54bf67b3765e2bf3c67e42a44af8c116cfe9815e76b681f7496e3246282b2711af0bc27ed4a22b32596658429795e440d90ac0e8206b9f1c2e0210d5629dfd4da04a9c33d74cefd88aa3e90fff2af9d4c851d14b1b3d056e6d0302eec4f101bb32f16db65f8e5d8e155f112db3f730fbfdbd4c37c78e4a137d376790bb6a817aa6e052e7ede4883872e0d9bda0e64051403f5f3ccb364d8f8ca4a6e918fc70639afc7ca8ced429b09a092ce87cdf7c77fcc8c0d4c1cbc0334303f9fa6489e1def44e328b2f9fa999602a512d98f6a54c4e2eea2237befa355134658ebef2f0bf127687d5c5e30e376fecf5b804df69d0ca38ea84730fdd9fa7f0f988d19eefe5eb8ecb2b9a88a82a25b8a6a8ef9f5678fc007a6b1f3d815b1ab6607277049688b91466ed308360102b396580e44e1b34167ea8d4c5fb17c58cabe6e7b68789d03478a9d1c61f2c533452a445e783d1b333171641f7dd2847a8d598f2c30935cd11933b17602338cddabe6c636b9ef635c46ec9b0b4565539cc0afc493518de1583981c1510405fe5578e244c77ae08499d75b956835444a8922d2118d2d7e20a3918b431e3f377ae218d8a91da760ad1c53779a4fe6ffcff963bac50a87a62dbb5d6baa10952b97c57743d3e87bc6df4c6c106b0e9fc6aceee58966386a2a1d154704bcb073f472dc0344b07529fb5a2025448c28b78a7afb7b4096e1de44336d4531d7dd92f2f98862648ed389ceeb98d4f1dd71b340ccf036c82c0a648f721fd9b486582a549182b75a50d04da103801b014b43373a38c987dbfc3ba432289b88e309aad866ac639e3c5e884f5c9e475d98339a4599e18e6cb036e69169dd3f8746acc2a27972046dc805e1039e5b2e4142857e254d4fbb9ec2ed52670d88d173f1b8bcaa5788d22595f023d181d65dbb2a58008b28c6da0ec29c15e420ac69218252f9ba1b0306f0bb46d4d866ddd5d0866e4cc4001047edf68d3f8e0e7f3af67470c50c15755225c3c9cbb8325c57f7fbc9953303571b270b473a49b9a2199c77c0355c9b6d54559f005979e0f2ead6ff3cfffac8c4b370cadeef5428b64f4b9d9a7738568c65a8f7eed2fa1be6c025e21fb7665db8bba591f2122f3c971fbab23037ac2ac1f9787e28f6cbccd3a8b97fb8c257f1a3f2b8eeec10e173acab2f323b71b2bb47855ff04f77cce748295852c62ea225467fdf876e86632971f900e843a4be345257977fb5d86f45a547aa58181e048e0caa94010917e42b40ed1ded3aa8b15c4d32ebf09c39aa92a9caa056c6bfd245955401ea3afbd6ccdb0419986a014d2ec33f0ef8d3ac66907b3ae6c72c9a0cf27a3a09acf5be7e3214c0772258cbc459fdee65003dfe3c021688860148595cbbef640285a98fe4ddaea4df838733bf699d0b07fa3ec18bce1b09c418c3c17c210059960997b052f997fc6e292d4384309b13072ab7018f4f9211edd1afb7cc536070b41e31a6b7a3efddebd11f9f2710d5262d4788916fe57af9a4efec462f3b4d593838a22ca61a6642e68ee3bc3a722ca4459b18ba2c18a085641a52cea4898a88972bc186541edcfb565556474b265f2819725348a5c316123b9be377b49f7655e13888b5b30ee09921bb97998c8fe7ffe92301fa0f5e23324715744c02cebbb475b342661bd9ebe525099df83b03a80cfdb7f7298d26e0058fb7c8efa85903cef5349663f89356ed1751e61413ec717127b6da9dcbdfd182ba6e13dea66baa762d737bdcf49c49b5b4ff7db75eab437cecda359689ae20b77598f0d8638a0e6f7f57f43280e017f2552eb8a3f87656f860283dad58e1c51404313017e3638d172f6aee652b7631fd74c707297c0e1054d9c50b4e8459c5ec55c3e74338b738a4c4e8552b340a0f1cbcf30bc758283ac7f49ec971fd835efc660f57f3c1f1230b6937ab10ca1f1ac119aa2e4c680ee35a5ee1e83b06119855af0ed92bb286229689cc7ab199e800e7a62fb3cea2b13de0a52bc4f2d6f86ebfbecf1dfef4e6640416868b87c7b3d48cae8f7b2c361d896781fe2109206aa93d4a0e044d5f691e257eed0aab6759b2b7b5f3eccc51f22f53d0f0bd5b5b894a56103e56e5289e8472c36cc12c0e9a7fb7c21d0e2f8e90fb576f05c9ed007a7deab536b9d0e325551830aa7a285da82b4dd4b276d810ce3c540cb1de93480730768a7181af3692052875e97630b3417d5cd563a27435a29faa8ee2f70d71ee2b637feadc9c9d2b43b6096f66a917621dcad6c6555c4128569021a662296f725b7131c75b0d363a7ee4c9e65ec04e4006952162f4f5f5f0418ee7f4d87a3ebd7f8aabaf95cf16d71bc90cf060d5950674cac18ad9f72ed2ad9dee8c0a3e4aa4810e07207a476a7a0be3ff45bcb5795b12f00fa999fb5eee3aa10388699ce5e757e5eeed52598ec8762c1456164b3f2f329d47cb38bcb4b7172308856af36e1a03d99aa22c5c7b4eb31da47c3321434cac274934ce8c74f8b221e0ebea4e8c1c9a2cd0be69af2d687415b53567398e476cee65b2ed86ea99f9a830a20fad8317cc2aebc49632a22b394496c74dd7b1700fc0542abcfac7326b8f1bd4e76511ae92d87ba57bd99a2e57aa3777a2eee15387b80c838e3db2fb16f156cbed39d75ebe83ff6f7dd281980d7b8db18dc09638b9a750d49938f7471631472e53aafc8395ce6e05ffb43cbd349ab97bed736cff553165eb153a8346094b4394d700ff220c0f068332d0bbd04d70ed5963011097d410215d5bcd6f95a5251791704f3cb19a3725ce22361e82555e954cd095f64163e5f9c77ec7272f044c5639fb6c79247d35d2ff7d5a387bf89c190d887a48b4f1e8cc5a752ec9570c8421c2dda9b90fd1be11ff415c16b15dca0181f964721b48d5866236ffae027ee5c833d3590535a19d528f77a8555233ad865ae995b445abccb9acc5a655626aafa00875fe94647f166067d34bb01bae7efbd46ca0fdf6b28a3e3a5416319be817551ce8e7f6044f108f3c3690c26252ce35fb80bdb379611b9a0bbd9764e6cf4161bcf527e081856a484e02ea38debc90121ffb84954229a267ff3800fd38c692a0ae48ca484393649ebc35ade55a24a17acc37b98c6550ac70a9adc64f241ad082d902c0edb2533027bfb58c03f044c71d85418aaa00801f0b51dab43db764f1fcfcfd545caf80631e219e6446084d9527e26515a79f248e5e616008ddc6480b46821c95e60e56bc39cd7cce1640fd4c4047b724814ea64f594deecb8982c58d43bc064f302b3effd548b5587f37147af752cf3cbf94c6c2c23da32e073669f2cb42aaf2cec1a0e181f4bae67f7d3afe61d18fb89c01bf388e3f26e99f41843a5c1f2e082bb7a241b8cb271e4b8121fd0ef26e1d58bad58c7e1d2776d19cba5102822fa976cd33a677c6bfb5e6a637e2f581767a5be7afa19f54022be44d82cf258112f2563f7a2a1f23ae0b425043e0f0c0fa42e8022fb630c60c1da495967f0b5e3c6f439b11704241ab81e40cb3665eca6b505ed1bdde07584f5fe0c14edf65c200e3c068550b0f973e79aa68e5d45ad0b08f4205ed5edea64c295908ef3b46fb55f1de886eeaf04079ae99b
def h3 : Nat := 0x1a48bceae95a71e76454d030ada3ad31b213666cbae3a799d7615212b011467140df3ef7cba384a8c012d8cfd941e2fbbe32db9678970427090901075e4cbfe38a116079cd178a7f700386340923180b3da1a214e2904b1d711c831f76907914361c38e26a4215e3b5638d41288846509b178598938f39e31d7400d41cb0ca3c26e93b1dadd41d05cbfbdbadf71d5b812aea610a6855926c77a54b37f77930de1a40a1d46360c2375530d1111e54c129375d8dfbd177c064dba22015dc95a3a578b8992e54c09131ef558764a9f19dab9cf2ed69b5b899297fb72eab0e8ae90e4eb1559aa0e27de040a0c5cbde7f464a91729b87d1ccd07e6471de92d8b5ae201ffed6ce4dc1377f4b4684dac75b3f65c59353ec8632371a63da6fd71eee0e7be7929393d6aeafcd4eb834ab815de31d68b9aee0ab1c7796acbcba903cf612e593cea1075e6877436595dfe2a1a31ed90de023fdd6a466f17f98d80c3363a291c5f1aac132f4aa043b0bb36ea204a830336fc1d61bf3bd98edf6e7cfa8a382cbf81ffb6123b47f8073fc0917a125a67c2af07dfc5a637da51f5254dac5a31f5e384757a8a8bce307d4184b38f64eba9f0a31abb9f017b744ed3a2837fa95f4c75e77dafb1ed950c3822410282e4202d02e1227648a3b62f5581e6a0d478e9159449e1e2f5c63b978a79778098c1349bfe4b2c873f99f68c90e9cf915a7c7ea80d5339d0dedca007b98e32edefb4dd895c499ed5230848f6df3526ea58ccdce12cc614b46205be2b5cca4fcc263606b035c08cf9c0ec9782772fde611c6065ffec4636888673a26a353ccd8774818252355387bb5d626307ba44bfe654e523c1c06cab85e76e481224d281dba07743931e4e35786a3db191393eb87a5182dd30ca2ebafead8a616acf25aeeb2a4fd0586b515d1d602b6ee36485a701bc7491f21f001ac16da888145bd7a614ad0cd052487039d0e02b6154f01d7e687643b4d475568e1975d0f053595926e53256297b7cf9214f52f76e25bb62de8a8f5110b810e05d504e4f3a6aade936f476f1886916d367c8e159fa7479ebbea4f44dd73bbe45474b91113600f77806e802a915177116891dfa76a455ae9a48ddc263d40fc3a2856b370805f0d91da17b13a257d8bddaffc8a1d771ac0393ba833e30a536312dfa661897fe605b038eba465d50e81857e7678df36745292833e48b30ea876313f6a43200c595bad5df80d130e6619f21b289e95f0157cd0dc2e58670f8c41b293ceae0ad2c10bc040c4f177ead2aa2b62d3916999369ae6a08c3d48004fe3e2415cb7ac7b0cd6fd066d50846c5c0ffd1c60c7dbf32c941670f3caa05732bca38b4b7f184c01ffbba0a226af28ebb9a16e0c7273a107f80a81b1bd017ee8766b6137453f42fc7878a7ddd10ad01f8cbe8d80d091ef8e161f3c3dc3ebb2e5243b139becf1bcb51499c575587f346d5b5207e5ed124cbeed6f75e690a6666d19beb040b2ab9cd9e3a7f89b0fd3cc0a94292eba597da61c85d8de05d587e0f6811d125fe6592f40d56394ca29cafa53eee6c2ab52e27d40ca409df18b11e1f3ec938e837cc0595061ed6914c2a574df74a9dca21996b9239d46af933adfd579a88e1f3a96ffd78e146fedf037d8c11cb515fd54ed55c6a1e6a21993c740ce15602b4c70df967269bd6578774b424c5b7a1a99170c42c86846d695ff55da6c16142bc7657acafc892dce399067d3a0e4be172c9a53ea4a79da04c3c95bbe1b2cbdfaa7f365ae39dcf9fc615f4dd67465d5c31b11120da3b178c474cc4af5f2d74a2ab765754e29af8c8f7166c2136ee32c3d70b7cb607cb353a1ada1cd0c3e485e4e0030e11eb226b2215fc253dcc8b2d14e68e57e1996275b1b8e23fe2ecaf40c50321c875f7dd9214ec2135d78756a95c9d8dab03ea52e6ca66c8c611b0a45babba0a26eb7140a25197c727c7059ccb2e84a2db7ac07aecd06b564cd126fb448ae3f80ad2c4f89f194010a88ada7ab8d80cc4d4fec65bac93064cbd2873dee834f66c0055b6e8c316da5238d3dc874d00514563be78a96d4ad6450b6075fd13eb1202a2d38f5f6f1b2ebfd7713f6cf756769779239ef15dd019d134a6f6f51f342405b6092df508dc4ecdc808c915ab1dfe47cbf467f55d0347605607e5ba1abfdf6b8951bbd14b0649f4331d0ede2068c24a435ca731b24542b1029e5e29320b81250c3a9ea54393c84e0f663aa3835eaf0f0d5eb320c1b592d6e115e2326d4af3f7c1370c77abf9aa7483f29d44d23ea8811722298734cf50aecbdd947d21732c259e58938f865cb1c2318756c4c981beb811e4a9724603a2df0b0c2e2ae501285311938ee09c895c8210be982ffba648009ef525ca83d54fb376377f025695daf8d1c099a5f33d9362ccbeaac412e4b9f5a0c5fa9f0bda2adef415a2fa8e3a0593d12e08cc6f188db460951c9e8a97b92f3dbc9d261ea9c398622911f2409cc973a130a4e284616f75c52e6fd9c862205745dc4b231c473e784fd5d159523dfd0e8cbedcaa366e568e6e78b73b9f61003f9abe709a86284e8ff243151d83029f439c3a908b91b819df34a3e726d283c7f1e08f3ddb4418cb3b93d0b0de10a38d648d14101ac0b1a48d7d43b07c47db9bd866e087c55b273c5df75ebb521533149303480e51ca1421b661e7e15a7c1cddcef802ac68a5992fd2d2b6e67147dcb7ab264071eeeec37cde662a760664aaf36e7405e3a72519e23eb35a5dd106aac1974f5f1699d5313ef22f049cf82bcb979cdea7f590795ec7c2ac00370b8bdd86c24cde41c15d878e673b535d0b4d6d0103d9b00b6c31c5067162d1196e38b4e3f7db3470b69b09cc1fabdf250d15ead04bf9066a26f4fcb0b94f868c3f119aea57d23b0b85366386a95e8ba1353952b8b4ee74ccce9f24a46219f3fa9305827597e2b5e0196777d496ddfdc68cd8e9322c7a82d2150efe7b84ab4ef018a17863ef7b3110615de62064dfee67c0edcfc4ca57cf39e1aecdb80fb0de4bf3d8981499ea92c1505e83cc7083de259881071195e8ed35f2c4faddd97bb95fe49125b948ae2bedf652120f291923d790db64ccb2fdf641cbe0aaa58a32d336cec47390721749d93ca2409f02cc064befc3ef235d25c687cad2f7dde3e2fd0628981f3ed9df86750c5272fb2d243a44aef452f6049690a3dac9c130672acfa2ecb57f7e33a83dd6e8718b732b25e9dfcb7b4b2589aeb74e2612f3f8e2936fab4012f542a3e506370bf8b2ab43483cb51fa6be10ee8d205ad5fb0543e943c36e64976d020a23d50a624cf514a8c351e449d1d5dd2ebca8701f560ef95e9d0d9ebbe4f960605a77e29e0e6597e0ef040cf18d9388e5410a984b90daeb7faf711ced8e942c6d58cb3531a3642983e8820846d48e08434d90ef92f32e4e24757553ed17c495fdbe4d308a9f4371fe0b2bb3d6ae7bd0974ccab676bbf917953058493319a63851766eca753ab2e1c7486ef961092826883e83495856c6c42aa34069162a75f449cf26c4737aca96ca04057038fce42e92a23a853d04a7585b922cf4ae917924d3dc344b318812aa16a3fbd0f5d16c1ba7302040d4eefd138d73e2a8eb7a58b233dd38c95abc6fd85c71241097705cd91ceedf6d94b1ae479eed7852af8d29a1b1d450b8eb27a9c72c50e057c5e6db83be55668b498494407a9555824a7876b40873d8edd52ce1a36ecf4cb6834faa5ae88b12df2ee983a8a90282ceb8a982c56c74b6fed675ab53662ff0c1b138e9943a874ed50df0ee3f12a346a021ee194abdd242411238e2099400cd89234636193cdcece1479ffaa0cd814f46a0a648780ac54cf1abddc51b8f877fb805822ce76acebba4ecbd9a7be4f9476c254e0bb6234d56e1554ac895efb77690c14bfb29f5b7696f472f98197673b4d49f88a51984ca21d3228b3b83b04a868a6baec2b703d14f7b649de56e6d48e24f8cfcd61c8fac0949b37069f884ce48ca37e7fdb06a2e3771255b1b117aa733b1b1d87f5cc0bf274e948c83036006f0bbcc76d0432cfcfd0c1bb161608fbc94d1e977d2566824ffab7c9c821c03ef2422a26399494d6160517af8facd561864277442ed7e91d1c82b5b827ca57d68b0ec096c7f7fcbcc7529d1baf39e15897f8efb4b2dd114e723ded4e5ff6381467f9c99f73ae47264053a5aa516a7f33d688c0d54137a3b934748d8edaf68667faacb17ab429ea71bce116525f6529d9a87b66d157d4d7e08669f8c6675545e54b613091c7e6eb8690fb91b4d7bd9efbe336a4bf982c260e1314019624a31ed978989ee170efc360eaaa6b1ef13ea8766a73d3954306df9c1c659ca774533fb45193d2cb82f9498155360ecf463db29c86d77c5e84a1f1566c1e299291cfc7331ba79f6f3b51ebe1f86aa931a60fefe72215e09903024ece9520c579db58f8c8bf2b07c7248e52fcb4aa834f3c69c9763abcd022b1d6bb56f8f6d538dd2b3275696863f348e8d9cf24ad3b5ed73f3820a24f9272dfddace06c6b1919cbc69dca2151dfc76db2f8dc10dd9ebf89548781fa7e306090da7aba26aa26529620a03d0bb4a765657dfd56188e31373ea86c7ae355e3c8ddaf0cc8a75d6a29bd5b3112e03f73f3ea4c2952286e35d8de14c5ea4ef716632ca84c037b443ec4cb39e36e95bcc875f678f1903d4308ea12326e793ab8ac98c321907f05640c016443db2603b4dc58527e49136314cae23ee19779d90740211f166ee0c5a0062a62ab265f48457ca0a2e0f31026d5421c04a13391818c8f65ed50733d1bfde8341667999c527ea5258a891ac64a23940604cc6d6dd023e7f2a4f920e049cc775935eb0849ccc4c8f25bd18e2d40e58b3debc895dbce21d77fffd23d82674a69a96d21755e47d802b44c8685e97a0444984d2f4ea91bf085b68290063f549f5b3977feeb7cedcc4b8c477e9616d44c2175d8913dedab15b9027f39c8a37cbccf094f1e809ac6228c874f1bc1eada519b767e152805f2de06eea72ca09ff872bb8d1d60362ddd48ae1516d31a7a6dbb43e4a8d111111ddd4620e3068ee09f385ca393397dcc1cd7fdfb7223e202dc8e6c71c02c19337f8f776c44c0becb50a92222f852bfb154d7f16516f7ebe2d8b71f2bd7114e5a50d5c943304d3dc99112d83f93617f0684640a94b239ea91ff438c453593844a8b51b0dae094999f0cf9e5a73fbb2ea741c6328b64ec96c28ab4246de8371a19a210b738cce80f485591a88ff67796b1ef0c08c77fbcedd209d560d17e4b7d919b7f1fa91285520ecdd83846ff20ae88067dc890fa113bf0d4e0825ea601c28121407ac0b229100b5478d45b80165301000564415042414a887027222556890d35727e166f3dc3e0bdae5da54408cff705c301f2f50974dc168d09a36e75245342d3bccfcfa6e644010513f8f96bd6868838bce78ffa9239fc31dac6732cd4488302461c8c50990df29a6e3ed11cfa59abfffa2c186e0f7ef5817d68c58f6de799f3c2f99c4f02b1900f13dcba5bb55d778f6c143581d009cfd715eebaa942ade7ce97fbf5b685eae83a030aafe17c185e7c86bf5f213b99cfe4425f685ff0d126932e3b436d2758cc7de81ca67982d9df00cb0b2de2dd50693a4ee99e275cf4608021d720ed0bcfdb43076cf4c50edc374c4137c52fdf77d198fbfa5a225eb2cd5d57eb0a2da351b13cb4733ad575a303b81837f52dcd7ede283d9ef12ec21dc07259f0169d13f7f02eac0a808d4ce496f9799b6bf6ed19d16001fa3d9dc5de98300e49f5bad1393d7e00c4c82e37e2e5c6cd028d8bfbc80b88828a7737110577b297817e768d9f060ddd6af3b85d9e9bfbcd75de3588603db660dfb077b62071ef4df8fa5f970b1f8a10b53564c799efe2a8ec5c00c30b256f2500347a3045ecacc25007f9c48e36e918823a3b89a04d8d6d4f616fc8e91fae15f61c12f946decaa691096cb0a75a59fbddc097e4dbce46a30614669adaa7297d0172d60a282fb858023fbbd9aa333e7f5cc2430aefe724cf47ef16c421b5d00f368e362f131029aa837eff32ffb51e1f4ab30d653b431e38cad9b75bac38fb01dc31af1d8b3db133155d5748d48d4aa987449f3c307502a67cf02d4693c24133bad483ed6f5e9c941c45d06ad0d8c04a013ed2263c0d0855d311215d60d745490a63feaa410dee3d6e8e086df62369b735185acc7dfa69060e978ac9056d5adc1f1c9df73c377526825c91863802355a2faca23b0ad54d6ee0d6d55dc784ac130a8665304d31d06dd1b42cedbb8352519aaadff24eef34d8dfab1a6d41f4f548d4c55da7feee4fe1a990e0b26071acd802c9c4bc6a66251697ebf6a8219f980a02dc62a21d9f91c9e4431f045e2c3d6036a08af844515187887c20ee0d637b3159eab9f32b1c84d7eb34a6e84ded717ef97004ed24ce8c2967fdad0226e93c268e14860826a48d5c18d4644662a5887403dfd489b2535b4ef6a8eab321c2a66b25b73306791076642634d30f25691e34474fd39fd2fe38683ca770a20f30b63a2d2bc49d2229a60b87ff708dbcc1735f60577dad8cbe16f9632d7b1d1422351e1dbe6f450e13114f6a98db51881597df538fdd69d33320e4f350f7852ff3ba0547277ead5073fa1e72930bc3dc930d21e83769d2818c6c2b19226c4ab8879b93f122f0a3561d693262e3e69c5d27988fa07eada00812abd07a14e6c13f8ede0d946b693861aaa7cdba87a58b305d6573b480f2bf6dd46e67611ffd9eebe57a1dd9df5b38e6c9b504768309d2902e8492c0b6f4c7b00b23a2e99ec9d3982247dbfc291db5455ad16c488fdb711f8a19ae31d8c10afd766c079efaad51ebb1f47853266bb65a681885f4e8845db6a057a6baaa0c2c3746ec044dff469e94fa136c00cb3baca4664444920a79839d9d35634d6683f00cb60f9411c700476c41eed8861cc3d42147cb8cc8e42e8d0be5b7432e64b2b73e968895727c1023d9ad1a0887e0dbb4e67f7fef49b3f7eb47ee701b4e3294092a70d6511017475568ed886466671f6438f7a2baf5afc4b2c84601f1b12b930a03b8acc886e4868b55c81013440217d7af69002edee30f5abf7b85f55f2fbf46d9d5c3cce0f8da48f94e6d5894be713c05a380650c585e0c0654797658d38fc35fe22bb6b79fdf9a9fe3aab46f4386d5f743d1cfc1ece509d36739adf604c74f39a90c81c88cdb5b8f06b9b308636fe44e3d3cc5f671eac7bcf9192c31a344172a2ee7b2a527bc9726998ab092264309c9236fd686928c4eef482ee305bfba81fed737c74b5ae6d34d78768b29fdd8ef8b0f15575a83b4fb2ff8b8dccaadd85e9661b5601179dbaebfbac3a589658222afffcf8775971526c022c83e24f27894e8ab5fbdfaad07a1e0d87f4f822291fe90e6b584d4da782ecbd921b12c20e3fff672aaaede48bc74bd2dfe7395cb8efbce66690a25e54c2ae376a034f5ee952b64d9f47df720dfcc10ce92af022526fc8002c308e852f69f7c59e35ec1fe44002692eb14134fd026c80d650769139c82054d67f10a34de831b87957958c99c96a4766f3fe750699efd5a72cc1ca67df8105d420e59d3d38d11eb4ac30c80467f8a7c714368864c7b433ea9e7238338498b9e1133326efd08eddaa702d137eedf8915a9a52fd83879a822b127ab2f70a0cb2d0d472eaa67df1a6b736bf42310aa7f446aa02c347ee54283a7f0d248c5f478c02f4fa50f979aa0b874d2e9f927bd8ff8a5731f9a131838d915052a3cef9c9527adee0411a2c84c8b833d8ff7fd8378a692bac9db9b83fb2f7b7e692b48bab4ffc0873ed1ec9fcd3fc86c1ba8164759460b40904dcdc16b90917d0d5e263f3eae1b55627bc6fd262abfa4f0858f895c763bfd783aa906b1a6a2c827116a1d251d5e90009ea19f0f63dbde2e94329801027be3f212d1dc1220f6bc6e079ba928c94fd18f2431220808d2f00753cab3183812b9180093f79daa93f789c97ea9e9e4671cb3f9341209da5a9f0e05481059c684161cb79e1b6a20cab94bcf36b9e5b7d87030b1fecc2b4f727675820a19ccd4b09d7bc3716a418ca95f66ab998d50806da81c3bcc4f64341283de7fbd58dc367e735ac7429d2454640981366f751976a3220ff78cee1469af55251b7afa2ce2b4370590dcd342df4002fed0c9263878b75df1720fe3b3389c42972c56fea1489156a573dd254d16316c9652ad224f265d06c50324ccf25f46737a632616154366d33b228116d774015fa983aeda1e2ab1fad456b884e3999245c44aab4bd7382352fa87839e6def6bbf4ba62f5fb45c21b5c9933b0f9084ec90f2af3789186dd3b4ba0718d68ee50a0cef7e536779944436380c0183cb1a0affb7993116f411dcec276da3dc94aa8be31f5c9486778c07f39031506a9073d3a408afe3f56f75582c2c455104438f2ce88f582a890207ca30a6f564a02b4a77a798b994b8c39291d64f11b8f9f0a2449ad53c0e778b568d52ce43a9dae8d8c118db7838d2469a350f69efd127ab4970c8a6757383d7690bd7033d9453bd2064c73c22b5f26f3f59b4828a78169d1a6278caf816194ddffdfecfe56de76efce36c06bc0f91f978bd1428ec03ffc55acef3815b76579cccf04f3d5e03f6080b9584be3c2a78821750e5d581797fac67ee5569d41a59eeff63ce299b0ec84320adab851b0d2e6ecee0b905efebc4c27e4e726e2cb9e6d3ca7100b38d978b25d0bd1cc3c1f1f1931d65ca4a5cb52a444039ffb436cd51bdc5bc101f6b6d440915bf36a332ba0e627551faa3612370fcb61a92c666a2816f5940f9e05742905cff3421e4fef61ba7808e1052e15f5107410af9a23fb70137b2decee76eaa30ac4ecb9530b7277fc973e9dfb6a9a42c56de945d1a2e054768a2442b7ceaa9ebe85d612fa36685c4f92dabb21b771636678d9aa5c331f01de0e9447841badf56d7b31ff03c2f328ce890057321aa30a9370a5e773228a0ab1d41eef1bbf6ac1637520b5927328ac1ce5d1a7d12c5ad3dff6c2da5068228294afa5c1747a5fa056b81159524952c1724b3d13b4b250d2fd8d19335488cb195f326aa539c7fed377066c9258196451ee06056a73028aec9cfedbff6872a4b276e74b2286a0386478c7b7db78574daf48f9ab1fdee4a4958a97505cde900ec803c992dd68bbe63309d7fb8e6d0cd67ff108419a1a05652c8e75394f3658a496a6a7fc6cf3a10ac46dd012d042bf0d27a006d80580abc3c8358dff7c838eb2cd650f6aa364a0d2f60223a36d61061ff5e9e701fca8ec0298185d00f001e9e572f63692bf9cb41db902eaf5da9783bd9182a1fc99a275201c79d607cf29058af5df659e2dd9f8e062a66557567d25315778c17fd7942c173b9c815b1722991f6f17b8c7308d873263e7fa08590b108c36f879ad5b3a212ec669fffdb28f01e72a78d0887f843a00023deaccb8ca12ea3faf26de15773eef6b486c0ca81c88553e1331d6203901c1369b8aba1633dd1a1fd04a234514c0f9d4ec8f6569bc8376455ba7edf68cef12f8b4320f6494c6d83e7fc71122ef3a6aa12a595dc77affd1fc0c6751474aaacda3f0799863c6f8c882d87a210d82790e83c93c097e38f186b2f234fdc7efd3a8851a4ed6d58fadcbbf13ed12862c63835670727730d080a20526adf5fc7521eec8c2fe2f168897e06d6b7a196618c5c5467402ff5842ffca98fabb57960bb267718a0dd5f3e51c701fa3f7dcbe917dc4b7666a247a9f10144ea3f62082da24aabed943f1dadc49253bb442274e3432d31f05154149fb3237dc49ee73eb1728ac61e27306e66238da9676960fc21a8b8a0fc9657c95dd631cae52f3536651b10764690f8977321ab34d183feeaf2b8b1689adc6c3cf41ad4cd51f9c1c7ffef4f23bacee3f8fe0f5ee0afadb0e0ca23691384c3ff0942f9ca9f7d995c834eb6def2a88a587e75af6141a734ced923be84cc13504fb3c75b42dfe874aa3df3a3c0189e97409cbd22217175bb1308a192efd56c4fbc31b82e4522ba0d43c3a8fdc0bb8e252667449cd832a592f0f671a8f0be607514c43a376e9f232e2a9a67a30dbd2b8c6fdddd259f75af6d2135260e4652259557aff2a5c4dafd819d8f298012a16d70ea8abeb7d6c141ec522c4781fcafd20d634ef01588a68aeed46a3c30e93cc2e683057a9c9fb8c877c0bb3ae13222801eb739be068135912c46ae277f93340201bfecb0185b3897adb17489998a013a3de74736e830cd13f3c4b4b7b0ace07c3aad7caf17767ab78bf25821b38c7aa0e9c106524ced2b1f9225912e8c82950d715866f3760d34d75a1391a4cc02ae8ee4169f7ab7f1f52a0124b860773567479db485d964a12c5cf97b89ea6ea7a049a210b9cc60d078edb057c08c63d983d620fd2c4c8226726a73f1d84c374a8f0e25201c4fe8b7694d5378dad39c7e3d2aa6f414b0548f06d38b5081ee8ebea292d2227060ddc9abfb543e9ec6a20398b9ec2e358696c4918af10e7528cade475c787f363f65d20f021525132242a0d7443436521a1c857935924febdcb336fc3b32c271565f9b8ce05f07cdc8dbd4a70dd3d130a7004925522fcf64606d0a0812e828abcef5598bd7c367d67eca43fac3f57710566ade06908f93930c787f6e19a17e6dc592faa01e49ec972abd1157ae15ce3bad2d7f11a6e781b414d0b101fdbe7b355c4fa9c293c406d3245d0164a923f7d1adf39154de3752b56a2bdf8f7cd1210d698cebc1db896c26118cc85da35bebe508d5f87265ac4101d6875aa4bf196599089f50910719b7f56e5993bfe4297cfcb06fb603bdbf30c2c982cbe75a6629028edfcb87fe9e6e2f0208c158c696cd485e951fb009c493c70d19c3196b1e31778fbd0e23b47409cbc1e278b0db892e849ced881509fab78fbfc8c0291c871b796185b26417678ef05baf4b7e187f3d11c43afe84a8f7c07c57153a07c0e9c5f6103a3bfd6cf4bc59e9982b4806a560bdc736879d50f5e4c9904de8ff623e3de40a8ce4aae8a714895afbcecfb24198c3272f23fccfdd5414853c0fdf16eaa53af08cb01ceed163492dbeeae4e9252464e3c9d4040ee9bc910b9a3d69090ab12114640dd6d6d13a34e23b80ea82860819a315ebe69ba5726b6b4c3f2c88393a3d6a3c1a32da84cf48d8242150c9bef18ca6ef4686fa6e99f47e3a4897265a266fa3987aef993fbcdedce08aff82e39dd6895a0714713d26450075e580059a3faa71fa9271d0722964f0e132df64769832c5675c42c1b396a7cd50593ad2c88e4dfa03cb87a297ce1a72e8ae4a0a729e8ef3192d17038337940fc788d18df6f439f33a18bf57c55216431e3b93f58edae780b77ce3909f0cc09c79f3148313f22e8af11a3445d9efc7d28ee84f2276589615d84ee71ba2bd9cfc10cd4efc9695dfeca006d523d867f446380dd9d8f99c08bfa83ce45d0bffa210b57e5d0f7ffa5d731d5ab06d8c25c4176263b54433a36dcfc4b2f1b0c1072b8b60a97b8009802a4184268a1e9a9c992ce2c230e338c47398d43f3128db2dd9d5e1bf9ac87390b6b4a46bab5418ba2ccd72226bf28c584a00e7a7c1339303b8ac11d243d3288c80570bc31df1d71df382f299768f27af2206ae88cfb18ed17de92ef14d80132ee4cb2190fa66795a2dc24677e5573b5d6d86efc3572b677581e3d3aa83d79e1a2fea8fe74fbeaef03eab5f006e8ac6685d56fec61a28077152c7e3a5f9d23854dfc3eb431ae59f455c4b96e7e96824404408ce5c60901c1627ccae993b37b0bdd35cfbe5eb90ca788d3a22dc21ecee38d250277c4b93f6bb827df1018f1aea394631a1c802665ef68c342aeebf5ce2d11ddbcec78e8bdb6e562ab1194291dae578248fc3c3bd666b9c2e35415ed27adcec2d0ab0da98c965fe6c57f039543c8f6e39a181a7904dced93a0bf96acac44207ea84405aae43ac0096f8a048bb6d48bfd791a2fe57661efc37bb9631553c7513963710659596cda880f2fa289df5e1af042306ece15b89784b3345d64cbeed10464b561c450865d33ae11b86cb9162c9566e8076f5b221ce27c8304ffcc6dd74a8ac10b38ac64626d4066fc8a1ea63cd0dc8b979abe9b972d7369709728b47afa18fb6a16c0c94d383da8626020daa67e82fbe9addfdc8656c120b7c4e8e16d7becf9726813ab6de6c07341058f4668b37f0d8f40c77525522becf3015f374ce55e833432d44f9e4ce0e1b520be55e9aeb3716d360ff36d6a488c51ac7a8820661224a23675e02c51e7011b04a5077ad53a899ba670475a2abfd5c68ed2af9ce1adaae9463365b7ad2981bc81a0df0f0703a2489e717da943bf3089a98b9fcbb2baf1aee36c1e1b4025daf48cfee82f081b660ce4a452e805c29573159fba3d6f078522672eadf45d336dd67f8379854e123557e3237240d1dbc73b4996b3d029df51b5ad7a589de5daae26965910c1a719b2876ef552528726a7e0bcff35fd7f18c830b78518e7f5f7f2fdccad1d4401e112222eb07d1bd63488148ff7dd074d88260d1101123122ab5f49ce790b1678539b8e93b22c73a0682c58747f0af49ad8bf5b935617de02440404224c956e501ef26b376f76167ffbe7bafa341be403f63e9774302de35cfe5d0a35ea1fcbb4a61b0a97c3d227d535c43d4a5a47da54e2b5bff52b17190568126e974ff3b977cfeddf2feb1cac590e4e10bbb35fe994e6778f2c2f8e9597a45bbf7c9a61fcb0bed661fccbed195ced705baad38f6f60ea4d5837609521110092424a6499dcc90b6a88f8e4de61a218077e315dd4fce77ede4450f8165be4a54284e27426373caf8a8729afbfac8b6b06e4b4ce77694074ca695e02f69e0f435066a9777ecba96a1c4214d2e076799c8d1d61e47e07b09a9c68e207a69441b583ac2367b6f5727a0490dd0d85ef73bbf66bd705910b2a894e2c36bdf50341098f5aa0a70c6288dad8906751dc8da9f1dfda740d06c255a9f94a4d8be16657d1e4b139c589fd4250abf69d91ad377b1003a5a73f174c6c6d2db12cbf67f9f1d1a50b29b4e0e0e79288e5312a6c7d1df0dd98896678b3cf638b2eae637f46c539586f30504ddc3c4332c9b438bbcb9790f399ca8167152785d2a1dd97acfc02024250c999315b1bcb1a6610b6b6e4e280925ef708930014a54bb95b21783c3c183b66be2ee68a854f485b392ea6e33d1ea4a9f043b6012af39ae082493d7ff7eedf897bc1e33586c72f71a34659ef85e14cddce1aae5017bad8543c9f2a793faf552d81806800dfbe7ac4bdd99b34da068882960cd0482a6007e8aeaf12be96b86744c13c46ddff69cf7491e565c2d4b173f922e8d9de2e76ece745e69d6a0bec4c5aebe15a67f693922dfaa8db550dfbde63278b89d1f0c77668478edc2c23d74917d96db6b2406d7d2ba492824482907199042a6b71c820d921fbb545e3648ae058e133e706ae3090c5572f7ce14059597539d65b7aad083686b46f8e3135c12bfb51aacea8b5701332781cf54d69e595e912b99446e8d61c910ae3f72665a6adca30c608b00f4b7cebf6fb6f4c636b5c55b6b46e8ad083caf1840f661244f40c96780d972ec66a8bd878c209b37b79d902c9de462978523c6936826179b002f949ac3e84575dbef7a47744c0b1b1d6efa57652ccd6e3fb9eab3b72fa86919ab246da49fbf89bd127d39b37847f1b555cc957b412596e10d7fb0cabc4e0abdd146a95808640fe16b6988d79765bf39f00fa1d6e14251ef51a4daebc11d0b97fa924ee8e97df5ddadd6fb64c2139301806fe22c1bec05917402d39f8c7a5ecd0e16d686336c0f50f81f723d54759059c4d949e4f29b9777bc4349a89eddb80e052a6e423154b469ef0779e65edf59295b7e5cc8e9df8ed09d18c4517b6384dca4e094bf2609e09fa185904b6952e56057460a0006efa9b55fcce40251041185ac9ee138a4d8fbd9115df947283ef16934eb2ddec78947007a036fea024ea1e8a3e555e745f601e85213206b9a619b9a136467b60cb3e6ba4b9511ad0f4923edc4df15c98a655c2afe4aaa83d72fd8257bed7b6240e1bf55dd99074e6419e89f5aa94eedd6af3ba83a08447ccdd6db95b13bf3db92bf86a9c18109727ec34d6be1a83a7f7433ca8e6d13bb3eeb0620dd835ebd9fb3ef09fc0d00b8cd37181c9f7e6b71872f4b50f61fedfc854f2186c83f209f268a7a17c561b1853acd734838ddb807d02b6a5fcdf452c18f9e76c6e3262b87aba83de683d52d306c500c23fb7995615a292c31f33f109b028c1734a8dfb1108dd3191a9434f60ebfda08f07dee929ae3df042270f24291f80aa68fe439ca4864b5cba66257b512ad98419714fb130a4237f5d7ca4d8924f91a9ffb4a9b337db17b04b86f68a8608157a4e5637bde384cae037c983b9785f132a5d972267c0e10d043de918d09a996fb8cd2bef8751db07046a63fd692c8a06a073d7956c2629dee29be3401aaa54c5515663563b9287185afba32db15991c0b0e1c061c899f8ffd04081495337c430bc24a36bd805d1d512b6a75b51e6c80883db7def11fb9c02d529ae1394013260ac22b504d010f8aee49b558f5b4bc555eb7fb7fa9d34dbbd5ece37e91d3375f4f1f5e16781d84eb7e7ce9514a13b275375a2effbfe842479c1a0c7f7771738a759d2835ce2f1633a8b9874d67ea3baa2d1f1743b317ed6c81258a0a7f4898053f6763dcd4a98cae02c5a8057d644455f32cc514c8f59e30b51aead8ab17adef9bae90406cce1cbd4d921fd9db7f6903a51a13b74cf9d4269a7349ce2c70b461e6c2c4a9496fd3e8fa266a97c48b9ce10f151e0d48d12c7fbec582392c5f44d57fb49061db0ed33cb4488d8334c0f966c15478e08c7c4bd7f2435ee149be810d987f171c63229042e2eb19cd0241f0268cb40156a4e6ef26a8556c622d13aaca9d981f869d25abccbce750d7b9b1c26d1841db420b5903296b915b4dd5aa0ecd3faa8840dae5adbeb96787443dd451ac46d37fde571e8940b8e213ecd4ec29630d188eb92b9290132d98ff33d5f1eabf2bc337bedc9a59b6e92de1039b54e0c0a6b8a4e180f684ec344e58398966df0c0af66d2373628f0dafa557b35f1648ac3636fa4c109b0a17de677fd9ca8e06f788b0b8c641cd8010bd2c510a3aa9fa7e07fbc1dd2080048dfe26b541fb1a7e4e8cfa37759a6faf22d2e33265b9d2b4296ea759bf94083a429e615fb7cf7efdec77e7c45f88ac7252c61048e8864fbf39e6eebc2c5509c0b0095432167d4fea96e696687efef2e951aaf344ebe8580040750823b3ee85d36bad3781392571da890982531e7c41d0de14dcbb51d5647e9da9c39497e53478e3c0697cd15b81538a47c497cc173d6e962b6e280a9ab6f3b267ff9b13af202a0804f24c5405cf252f146401908dccdedc9029cebe718c60d3a02e162cf8796b718361fe2631c1c81ae5f1dcd59ebf6e3fba39db6dd914de29129c94b6491f46f5463eeecbd2fb27dd765238064b16a14b6a945462fd74a29267a2a53d9e808c7f9134c19d04008b5e274cc008e7aead1556a10398252028abb86ecc498b1f6e045389d8916a9c2298a42807a6cb252931754e7219685206eb2e016b51daf76c15bc3cd91ee52726e84b76a580135dc9bd40fbc4a8a1976e106c96b7fdabe9aafdd74bb5710c23927d628a5b75c44f6552461a52c34e8da313590eaab49eea03ef8478f005d37139c0f134546210b12e671ba00c609a5408a460f52d8f81106e2d67ee14374cf2e5b0f614fc42b942e8cedd88a6bb22b37428b94c1ed78de4782b8cfe0af34d7a414b93d949137c9ee45be2bc2592437d19d29a7431ea28d4103731d73857e7bcdaf81e40b1b5c35ea9dea389e2b56557a6eb66cbcd230dad8d18b3f6829402182e5072932198d62ab98fff4b0cba2400f81136543d84661c5359557975e7aae8099e2112f92c14ec97d23725a964d6673d895896dbdc50b15523c16c2d6e17605781e2a694eecf586a852889f2ff32b53e0c287c8decd370c18bf363477c0a70b8530ced7d3343864c609450551043fa8ee50161c64714d927a67ea014004e56bdf11c7301806db1e088039c5da7cb47426b1e16533f2f9d58e5e4f315f334beb1e9264cd0045c407beb78671e8f5ab6c801dbbce1f0253381548b2e39bd1b3bf3e0cea3b545dbd80ab06ed420483efccb05e13fbe3fd07886bf9935f4f96e5d3fe4d0e8966f58901f13ce17b7d2420cd010c9132d986016929fdcd05775b4679868d972e469b26bf6c1eca1adefb427ae601f256ea97bb553d64cdc022f6a232c1fc90d9320d9a3c18ec931ef0903249791920de7b67766a0671cce665641f255a322eda380782165f41349536346f1babecf5c2c582a0216332c7045e66e8bb0223384e689d372c82edda2800f61690e4849cba8e9b40ad22c790dbaf9ff6afe4a3cc7f481d4adcc0a45e6d093f955466fa4c8e6eab5c001d6404a08aba6b444d9cd81cc0e9108e1baaf28be2ad3027e8efc71576c0e9cc98e6c43bd0af0f58aa86d292abc9ac80483bde91ded43bb76bd1274ab507841925cc4505d129a39adf0484a4160dadf01f1610dcd36370cc193205b838bd6578252899db8f1e5dd5acbe50e9385507b6112058515b022c83860fc66b7c5ec382fdd3e7d7636a640b73f33fbbeda51dfebb675ea02f516002e1cf8f863eb6c5dc8588af239d943a441e9c01c37d5d109317052efbb
def h4 : Nat := 0x41da199bad59aab0398e4258a28c7e6f8598b8c37f1028f8c81b59522a7bc7f7d2d132869156c483e377ca190ef234775e36cdfa1b00b1586d11320943e496f5b4653f409b6a8e414a9b43416f7cccae0cbc27a2f27f9a85f49b171db493e42c94ed9878d005f0004d409938144a0cc09d773d01f177bfeefdd69039460d780d5d1e3e2dd2d4666fc184c6332e8cfa9ce06d698fd001a01101230647d213e9f707b665cb4da6cd5e4123688b112a5b9a3412975fbd3b1fd59a36f3fd22fa675e41b4319afd22e6c6af8e6c9c428122b41d5113f4276ed0a4c690576d06db9001a408bdb05ca2e915e149746bc791392ebf558d4837272c71552b7a3013ec5ec75dba6c5c876c5068b4ea7f360230f98ca5474f132e33eef3c3f94cb50a7e9defc27e56810646d55ea079971a2c0c998f33dc9f307de80c40c6dbf50ad6616a6e154912cc26c6b81e2062e4e46400f7622e194bd1786805989259045193aa4e8e4c1972601aff04101b3c14ada331e8d5cdbba6ec5a73baff385c24823e126e1c65099d35a4049acbb0f8acf9bb911919b4724b5ce74cc2f6304038cdfd5139cbd41f8180baa6650fe7fcc902a8657231532b84e3ff6096b35baffbc3d1c46b3110713a5beca3cada439f06c4fcc2d114683b52ffeabb2cb3487b6e588907e5582dfc1432d0330c2aabe72ede9776c584ae6ca4fe4c46c1d10ddec183ae7a6275180b6e152f849a83d3584adf617af26eb7f0abf7db74a34e1e96eb901f32a5739d60287d2439d1bd76a43262b31b42f4371ea2b0fd8f1a0aae9ca62ba03256aa96a985f7829d25647ec240f0164d503d8a10cd07e5d731cd7a45659efa4f61d4bf2a8d5e45d9b1413ca6e3a822e1bac19a2cba6151eda73d85cceb09368cb967b40a48fff7135beb61de41a1176f8847016eacc1ce8a5720254b4b970026c4752629690bf22f131d827b0382457c9fe987e3ead535481275bc6f14aa3eed8e151b63e3894c5522c4eb2d55581683c0f2d4051e1ee31d2be33bb6bde728bc45fad15623bbee900c72757486b2b5270536f873d3aed6c7d52ecba14a6da64b567a6e6bfc44ff4454c3d242d0acd7c36e88435cc3059ebf565c0b7250fa0205c44c1a3d9600e39b0134cb8e6eecd74a9dd4ac5ef8688271c6558e733a2bbef858b0a35c255f70980c735db3b98e9a8bf16b2077118d1e7d5c71b4c2fffaf73de63b827a9f4a08cbe47dfd67e8c21e57c2a954018650bd1f731908a8fb883325261449f02ea24709ca028d7ee00f3815df761b8c93783d8448d53129f49f0de74647fc66c0e378a00512bba52e158cbc16591fa8088de958f06477414fda16fe2b3d031000ad7ae52ae472d3a1c279015565340d3598061e27abf261fe3fa3c83dd7e41373bd61b6a26fbe7066b92cca9dd0b0966e145c5d1ec7ee0157c042f01d4a2052acf3e7dab86ce2b20e72837af36d4241a535c217c31ee1ef25de7eb320963eac5e6d6fa92689521155295d173707e623b1a7832bb08f10a16e32985da9d77efecf6d6e790c6260caf25b0e5245c9bb3f4fd5c06e849f660206ac0cd9f0ce7f461bcbb37751b3dc8ee711abe04400ccd1a3c71542588a71fb490c2c0e87f95b29a4fd3fcd73b4fb511296f60796912a61cf3b851ead2c67ebb6a3640c5ed8ad17aac11aaeb4f742929950cfb9b4e46cd7c538e9d4eb67b522a217182afa263ae17321582f2e9c797fbc62c2c8fd338eff03faff5dbdd0f2760e515d3b6df3aa7bb9c2bb58ab7f46fc5bedde51d65aee73506da4169f19ea1126d6d86f158ad7dc4c5a1f5d585284d2ab9225778d039ced56283da1ada5c5c55fc89d7a35e60a84e874ae296e1952ac36b2ac688886b47a314c24d21de279949e7b11668e87a7ede307b191116a86b9b5849724a69fcc0fc0954d72bc6651b737455413665826226a580dc4347e944f8130dd2d7c247f231b10a0534f9b01c92fc28c61458f9e76881d8e7a95253c8052da2bce2721691d4e6e40dd862277f596bcb1b927008af8f20c9dd4e62a473ea8e3c21afdc11ab57a76cfa586c1f86536ba151d39847ccc0e036b6af4e450d533bc63628e45cbea83120518d8f9ecdcb8b1d986e555c149206f0f66bcb388c9d4f808c27e024549523469d7a9773d102ae1926dddf5f76dd51019bd9e7f153e406d5aedfb2b145371ec8be58ce3ef3e11fe5d8fb0ff8a2ba0c9f448063575aa759b74848afb82db74f61db14f9006b238b1c31165282d3f0f396c0f0f85cd969ce2931cde21d78075a697ec09b91bf1df22d4f3e7f1b8b28fa1ddaa726a2ea535573ec81ee9e8d0dfd22871e646fe225096b721d8d204d57ae091e170b0638a8017e9e5e18730ac2f8a0c8b4b118d74011fca913d043caf690289733f81bed29ccc3fd5604ee7b57d55770306e9807f5a0e80c85274b94b60a3fd345c2aaaf835be43793e39d01d8120372ed3c57ba6083482d2b2771ab020583fdc4869b21379d3dc7f71be941debcb26ff60fa21bbc0f44884f70f0d956081ca69a35ac0af7877369311627504ad2223cfd4eaf0d9412528b803c93e50292106898c31805c7cd484a3e811dc32508ca91353164d9ad65ede7de9751dd2dd31a510a7830a70eb65b2f75a1a0949bb9a59acb3c3630bfa2172352a003daf11773607bc5f58b52c9e3cd753b34f689ce90c5f0e561b36a429d7b44b8d6b7c8a4fa824ea92fd6cf4cbc696186cb5c7e40f9ec014c72ea13973e18bddbebfc5b54273a78ed5372744b9c3c888f3ec3f0c72b6afe14f00d991097cf43775ba0e78bce0221d1a035d7b9fe6c3bab06f482211d663f7cf0139267566d194dd0be2660d8ed8c88210db5fcc2d43b2e8b470733fe38769685f17a4b85b0ef3e11a4ff649dda14129c4217218dd634ca82f6be6ebc3d8f7e2cf5fd98061e4e4a54407bfe7ed3ab0cecb7d5a27a2f9ba08a3995a7a3fe283b427e358deecd7b1592b4b366f720ded1ea8ebf0b2fceb723de3a7e608dfe34f0d2b4a150397d4e476c96c697948758a81654e6f5b34017290a119552f63325141aeac8461aee95d121c67cce8b91be0385979f66eea3bbeb0a1d23b75a494f06a81b622483f68e88cf64319bb92a78002cdd6e3526852462bfd5e789a7e63970864e53642f7cc6ea5c4a2b8d7eb8feca3abce6ab391a72de5170baa055956dfb35b1ffae268ae48dffc62d24dd1c106a4f8fb26a6e3191162c5e3eba17151c2f61cd29322a78e629fa3aa7b5aa0ea3ffa5bb9d935994d2b3ade7e7b930295b627440189393f590552a835046eb3078ac942d19df883aa1d4c2d8d49a29e7d39d54dd7a3dd20a9d8dc6b6e9515522270b1fcfd42d691cd1fbfc024b5ea34567b5d154098fad05ab86b613b86dcf5794f498980fec155dfa0a1ab587b036541bd884dfe309a98873e2f4abf00db88f9d307514885689f990cfeb384a147e91e19757dd1f7bbacb66522c870bfbb265cb135e76cd6c34eb0b854f969fbe45c93b9b25b5d72a71beddfa1a4210ffec079b8093e4df3b7cbc1196ec8d1866cc98f56adec180897139977c17ed6342ae5098bfbcbfcbcc40b6269fd94f549793056be878efd12abfa403e428c41ff03aab62ca69883891a033a6977fe67eba33bb55334aa1b57f9d276c542629d58718d292c2edd1b9e58bd2c47561326c3106dc444998f4db041e815be51e8b8318c90419335f6e21c61797f45bd9981884f64176922e96a499c97a1a371310034af2a04b9dee25973f67caa3acf69a6ee9e546bc5c534944ee50d552cee2196d3a23ede874eb6003d79a2c632171bf32a8cc76fa85a764605e0aa0fab9aa4096a25cce35bc2b69018373e7318006c55a6b6903d38852509b46f424473d3de4874b4a1498573674da9bdcf50a1e8d91af911883444c94027f5b6249eccd3c71532441412f087ea5262942bc91313ad9e74ab1443ba4b2a9b588f3363bd9e0a1c7f8394b8b2dbe57170b171dc91acfd0094a6b58b28492e6fe0b2ea3d62aa7c294d3cf0f468af3b73f3a22df4e49ff630617d8ef0325305fa5bfcbf8c5da9085344ef45214cb2e7ca11343773e7cc2ef36e4b32c7a33a9930f5cfbc3b5d63046a566f3e118e8d8e999b5d9ac4cb312d1b86e0501c0f360cfe8e1e3b0d3ddd52ff3579e7fceeeb514553c2e646bed0ab88dd34e95c678cb4fe808cd9468655b45ffbf4758346fdfcf0c145212ec7b912696277cf5d006ec8d0278420d3001f963499aff70946263a8b616e9906f93abac1f05e1ca34c22ccb5269fbca189c6365e067862a2b8d2f6a6402ff063d5bfe5d24c10228216270037f4bd1c7684d4153760850f80350564cd158f6d270718a80a373ed0d9c6d3578cf77b47fbcf622dd0a0887ced683d38e756d27a456fae4b48b57236aae24d1a4f4dc774d479302bb9ebff8434eac0e58a0f53f2edd0cf1edb0464609da5040a9a33d1daedddfc80d0e360cb0984959a43f1035bccc68552e006e6f6932e11750453e3800e67e4510f2dc9e6411cfa382d093931c03dcec3e2725455b075b347f1e65745ec51c0993799ee86fe874c3df4d7090cb31c5c3f92eafb47512ca5a15cb30fac602cc099f81b11d2225e5d02213109ea891390426ca3a22aa867fa5db1245594631eaa0b58fd61bb2d409f56dd5900f4e7d32752532e955a7decb830179fb2b8b266a6c72e0454f7650aeadb0bb4981d38c94bc69bf8b0f9391b24a1b583f7ea572f7b76830bc16e71e7e2f755e1041cd41d1d089c47c33d338299b933d32abe2831fc3205dd95a585d91fa8b6252d7a2910752345cfec5e9e79a35aa4d38d5cc1267353b770904d266ee8c047af6d94aee476cd5b9ffccd5f66935b67b027f4331fd139963cb9fba0c3eb04b7490ea0a3dbdd0c96979e5bc98286450f6900468f5b854914ee04db33ffe2b6e30c271b4b3384e848cc75d726efbc0e66940de7c57ef109af80c6e6a12b72dc9c223a76490e6c562c10c6446cd464d184eb4ff7ec65168ff9749efab46aa57be7f20d3cf19a2d85004dccbf80a7bbca443331e7143c5b7a52aa1c3ee43909586d75b8594719e5d1e1930e68832e2c2abf758c4d545f373119c2ad5eed6114aba57cbed0e159e0f6738fc3adfbb60ccb77036cbdfffd12ea0ceeb15c9db18b13e97359d0624fca1b7b45044588db781aa9d3287fad7ae5b52eea4a3b6efc05c8b58443c31b08c9675ee0b131b3fee1ff8771d72f1aaec1af4970d26c3958e749f3003d5c5d40ad09c04c0576386197afbaf3130b252cbf0e4346da23ca8cbb5b71447b27d78e3b86e5a0ab0b054fff51be7f543e2fc7e6748b85b5d56c6084ba93f8399f98cbfdad263dfa1d70f766e271e60372a5a99cd9d54e797262abd3dff08a158f6c7c7b5b5d37c951f183090d82ee69825d32f20b183d23cccd329343ddd42289d847fd416891a6bdd42284d83afe5d4cad88f01aa8681d7a000e2dfe3d0efcf07ff78ede4f2454c8387937e0600d8ddc11ebc96cd6d334fc470f80ee62731a0444c7fa600a0a2dbc4f638c8fa80ae2e4ad22c7277cd20cd685d1e6da4c0d8f1c8cbc8657fc0efd705115d87c972bb5aaefde7e5cc8d6b15e76a8c50761fc43ecf2c1b4a98e8db0fbc1f25f05f28805166c9cc8cace3449a67d39abbc60cdcebcc6a32f1e009eda05c2995ee4c37c50498f4a238cea34a1bc138aac824fa7c7b17d895116f5d828f19f28da859ad9fae66df628a1ff4ba3b2456537b697b9db7aab983af4bc932381af33619e045cdd9161dd9d83c4e0aebf1295c7dad4e938f4d1460679170b516b99cf983b6f3c98e04393f2d58ba1efc27342c954804ac87150db6604c7ab9f544995f9219182be002d0f545304173230631028c78f1a0793d6844cd7dcc4abf9f9d5bc35857ff70768c2eb306bcbed3eac52e19904197274aa302c48f2dc53da9c2bc97fd2933318db6bffd27b61b310c30d9c68781489ae8be033457b673e10e5405eb86791de8d35884d2baecc725aed9e7f0cd0e5f4de2e6e1ff599cdd174ce751f4a283da6e5ac9201848bafac7d20e6d039de9aa5412f0d6dfb49f19240b1301d01df8da2cc62f0e8c78df19bbaaad36f4b0d300ba14c613e1a4e29c8d377caf8812e987775b25302fcf5e8753d09f5836a1de62e31ce3e46352ce0f0ac7893e5caad30a0735e8168189cfd6e9822427aad4da3c549d29e8bcb30f2a57194a68b8010914fe62bf4ae4867806925206b6b02c57558a4245922419c4b05cbba16e9998c648e63492eb715aca3c4c369f99076653f16f6beffc5c4f0e9086662f97642c3193c997ebe3719f503cda06848d946ab5ac967ffeae8169cec5d8dea92aecb8d8150284c5f2a4a72a2b8f1ca7703bf333d8794caed90e3797e1503d9999aeb7a8fd1c40c48bc4b24e86be30e74cd1f114b07190b634f55c7a8a59a105ac09e8d99065ab6266e1d8ec346e56708aeead66005ef513d660f5c419a71d35fdd9c6edc941bd569ce1c1dfb4149671d30077934a7120e1cf2e39a1ac64713db7e76c9d1e669c0d2327e88e8302bd5276fc5e82939bb0b4163f196691df85298c61ebbfe3cd164a055bd076df866bca625e336b3103adc8b27cc8517dd67423a8aac988d96a432ff690ebbf7c31d6ec0b6d6d792d197c233a838b28aac922c41c509ee0b88983fa0bdf74cda8eb387bcda8b60eb5cc20554c20c06af92ee704c79dec8fc8f0c1d548058af4dedd8aff42467b7901cdccd563907045c4d4a4cac5bb681ed1ddc19f8c0b6617e6c784422cb8bf2d11ea30b04b2ad89f7ad0e7e46da6bd7dbb2a11dfa7c99b12c4dec58e611995a2b9c53bac8c4aab6b004aeffa32c2f53171e14a224f1a518e88720ae160f35df5792a3d89b2f88e4f182b0be8ecc1600f7406f038d026cf9ab3448d2c29cd97e450e4dbba46b53d4b893174635f51cd924aaa15d4f666455435e163a35bce920696aab5e3c13612dc46daecb8fa0197f41a225c7ec387c4489f24e7e1ee0ac8d813cb662b410ea5da640a71899f003ea0bf91869055aef0a9690a88a7b0d8713e25fda916ee92f62a8d21b949f4eb26cd06c23a35811dd5a35c3445af58451ae31103b63dcfb54918e24f11f51f467a4b46b92a2b4f159c842ab7a2f7b99a05baa734042fbcf08e02e99da4f0b4cc5e4a431b06d4fe4057a214b65cb488688e6a25a208268f97409e9da8d7a039a66cdd779c7199e5c557d8fb607cd9a34ecd2b8e09c50d9cee96c373200b2e697a7cfc8be8fee2f24146c7453d95e53609912f049f5c032583b4a15e0f95600b211d6cdb00dae408c0d8791588295de8543c8fb48b9012527d47a5dbb7feddc623feceffeb88fe8014ac797de862aca3413b7fb63bb7f22c28091f23b553e382e9838bf1beae6ef1a9a46de90812af5a7ee1197f8070eddabba00945f1ba45ffeb9edfc3bebe6a645e268a0ba13a740b52c706d0eaa5b145d49ab49f0cfe7fe01d62a917ef49d678e4f434fe42a1e4de88e3c89e6c03c146058c66a3551b54fb26b550625d7c50ebc995885a1fe854223f4de36178bf9bfc1fd518ea8fcb778f1ffc8197a0ce56fcac5e2536ce4f49174c67cdf9dc508f6f54db065b7b43e0c6d6a5ab84c7fa0bd688f3dbb0f543f87b2195dce2a7f18f230600bd94c03563080fc2f40f1b8747dd0047e0e393b3bdcc65ce7eb9ac91b6d25dc2e4d700cfaa04caba2d3ee422416701ba794dcc6c9eead32a14a1580f48db581ef864d31b60ffc3f2aca0631cf7ce67c128e9a6b72ff8c8852f23815bf2727984494b880889d938450aa02aa2f9045396d83a38d72c66bccae0e8790c5e76cf194c3751278e621ad09524ba4718bec05d3c85d096cfebcd6def17034b6c8c7a67e3b2a324be15cd08e9e46fcadbe569a0a77780334a3b4279ac211fe57bde70e329f76c543b781f102ffbbcb41300f3f4d4b22697862f45571a59acaecd7e04eec2c5ca242648d6c39f45e308637dfcecaa3c9551cfebc8cbbd919ef71a631031b69dee400796218e0ac76a1e05de1304d3220cd506ee55d00a0f81503016e40383c2b2dccce0e41f665085d496a9ccb076c66f28540b4a9fa6535913bc52c5f8df7785335d68544912a907aff9b1d3c0b30c4aa313b8a13230f50306d84883d123ec5285061da6d02c28afd0b15ca7e6ece5ae6ffe72cb467680e84b84471f60c8f9eaa404175277ce06818dccbcc994c859c4a6880113670fab607cd8b3a515146c3fc4f2636a1b450c91afd4f8538835c7a64c994e92145123377d1c5015d12a0b3cc2d29ac04b1e5c57085158d66c1968401bf8c2878f84d7b1488a407e05924efbd7c947000a7fa5642a743b3546e0c62d37d9b7ab1ac5728ec10ad56e696321b85a097b5c551b6c940cde38372dd021661f4ca70586c5e02eb7288e98366b03fe05001b540f5ccf29386036753e49c46956d00b5bbed1f797f1c263277114453de6f49823308067ec43af9e3591452c17bbca861eb60bdb932c0b491fe4c8a3efb7af50168a39a84a59be74d37d55d82b215c16d6a98dce09d6419ebb15b383fa2558a26668e27bae9c48af84977f361ba8b42e3892cbc5364b0098626aa9ea20fcb4224111c2a90772a085f65ac9546d3077e6a174a9002a192d83dac7478c429d9ce96ec1bdac78e6bca98ee7812c8e20ee59dca40708ba7e662cb0791f705033b2fd300e02dc58c175594946a1c150e962fafb173b33f776930bc5420fe80b9ee736baeb95385fe7be492548b7d026322e28673b76ed205dc0c1df6865d703ead82708354e17705b6d27d8150d8982a87131dd06c24c24e471eec24749a72f073fa0110dd452fd597129839fb65504f37d63eaec8fbb50d809cb38e1348f26b718a589d349e8ab805eca84a2af4891df06c06ef65205ca4cbbb9cf0a751dd9e52463fb0e35465b8e4cc0e59f2575a350b1f5cd3b7b2609d9335598ffc58162635175ead85c378e14a0c254c095525fa1f481ea57a7353d505fe6fab099c5864055948565cc3d3ed4cff1479182bff1243ad9f8702140c462807fff965760263b9d21b8787be279cb1c4aa7f40547b06197e86659eb6e727e5b346c48371546645b79fc3daf59ca22ce9d63000d0448ba5852f0243752cb3ac2e4f6d280546e04cfcb9db4f56b5982b48dfc36be0532eeb2549a35964ec7019e4eecccf982396a55c42d88cfbe4d348778e8b9ac10ba335e10d8c9a549e3e52a16935933e3892d06a3cbd8de1c10aa33210bf03309010749d5eb21491ecefb5d48a8e40233884f41a9e3cd9904c22ca8c39ca27508efe9a3e9bdb867202472a6472db3eb5a34a3cf84e0828a05c3e2a96496c7c4bee63e06d0138ce9148b365ac307cb3289a6c446967e4376d89fb9d8e6f96f37c03eceb427947bd7836477fbda818b1f1b21767647a36488e388464c733f2a9ef472e6588137d9b323572e76f7af954415f7bed0ceb3d45828f94675ddcf7be8aa3bf0c7a9753b9475840a065caa2eb8633fbad44cbf5603270bd11224c4f9899da8bf78fc4ba65a775a0a09bb86b6290b8b612e2a36da26ea7f7f70256cba5e94e6dd1b010cf1ee317fa311a3238c0b0bc902a35adaa0864e3b81170247875aed764d004a8e89c4975691243033320aa00967ce75b57c4b89dbd8bc1d0987bc31a9f403da6ff2bdf9565d2bc019e11b3437dcf53ae092d038d3dd8770e4bee003140ae20c5dcb6112cfa13fce90421e288c52b8c37b7682e60dc471d4c53edf703de4d5263d257008f7f3c68e04c8585ecb6104bd6c836d37f6b5a7f02ee0d71f54b95f8a1310cb15ba50c2b5da0037c8a6c7d29bda2ecdba4e2f4eb67f7b94346d039198e6662256417797bfe02653e65a377c658a109647e27b9a2fd22238c11f84e5734464ec43d70c8d07ef6c8af297435ae25abae2727d6392200e7ae7442c903e8670a9815ef33de75e84a9bacd015d806ab24b1eb1dd25b07b12305ea735e080e2c6a997b82b256af92f15db7d164875bea7dff30d270033ec5701525612590bd3c417c4d2be8054552739c0cef36279a6fdb70e8a7fd5f58d9070dadd315669ff73c50be1e251e579688f9ae1820982609f569f674fd0a6d261772d65dfcb6bc0aeb258f26f611f35cb49671ea04944c48fbbe10044299043ff688abafe5766f6619d1398716a69c467bfa48919000904a2b296a802e212411c828f82fbadc243431a29128f5c7f01c2cc862ffe8ea7a3d5a6af0b6d7fa0b70b988fe008aeb843134bbcec2e63c0eb9a4fd84fe73d1079ec58dc15c0305b7e59e1e9bcbcf544d3e825958d27ccc2b3e6f6a60df4e07d68592299abc47413e446e62ceb0ab22e1668e5b139b9bbb31267346e77dc923c49b499a2fb5b97bb899deb5ea83db1c01d188dd3dada3f4256acbe720d7adf7614f42aaf3750b57d90f1c35fa2d50a05d32c16db78245f5a213a188213157bae92cd1bab6b9da216cf4a5354a0e8ef3050d27b4f1ec3f0180b8b74f6c3922f4fe41cf3efebfd6de3b132b8bb2bfacdd8a652f4c9b2f1f62c436864383db4fc616cb30663dce98063633b8ad3370202462fba1d5f52b220fc6e88586a8fd39974b68d1df568d814c0fbe0be69938e2ed636b13fc022497a594cddfe7c82f776b89f1482bbf70ce475f3b359b6eb9c7887a5bce3da096b9bf24912177f2d1d8777e6a00fdd5e93ce2e8f4fe9661f063d86c621a16da09c3c7cc5fac555ae6bbbfc1d812475d17afd0dcc4fa0c5b5a820ef0c652b5ece67d006b2dd1bf695bb27a0f6bbec1eeb3307e6e7ddfbe2d9996da58c6bb628197a5bcd9658d42d6349db3fc58ff8202ea9a0e64ab8be61b63cb5edea0bd9695dc865f684ed02e58aa423243a7edb0367c0fda8df2788dd8ec299c99f0657654b93992537e35133eb86857b80a373a2ce4201604ffdd319a03200ad020a9db4b0c4621056ff93b9183844ecb928fd977670bd23a16bd0b79dde9be007d83fb0e1a97822320600c40e67cd8ef6b3416500b13ce804ef98f5e7c396c187a2487a4aab143b86d784f0d0a240c583b9df6ac7b9074648ddffe9c7698007b8a9e7643e2b5e375772a0d27adc52b70c2d697c6f095fc6088a0144d65fd57337d198ab93045d5623f4c13f5a4fa3dff329933c9f423685f667d3094ab2cf84dd138ab7a29dc2f1fbfc63f353d96bdbef0531d83c2a5169a7455abcae1ea0489cf194a86f5f692f27ee021c1824317f3b60ce8a954f5ebbfe16f780bb9361d6848a3de6fae9c5413e61bfd4c05715eb4e5dc0b2e8f3e96bcbb77f543d5db7b5dd469b4a937478c35bc5efcb606b3e00995001b7dcf3c7d16c2b5aaaea4c08a745d64661b92c0ab3290c54433bb2e2659876a400b1f86f73335d3b179ab8934dd1a055c71935d3532ad42f45cc3086edc0606d74f6271517d0c107942bc64ba0dbc8b378a37f0ec77bac7f08e7d00ec9b272a7c4d2371f7b0c932ef32b964a56a79863f1a7bfea78a3149756558face375e0f76bfbf5bdc7ffe685491b65549299ec0936d8becd496e08d0543c4b19d3de70ec6a75e7ba739be617ba31fb3b2004fe986a1c2aac4a330e2f125bfacec08ae4a5c495292dccdaf57831cb3c45e188c3ba5c3509cea1e19d750cc304b6f6085847f45235c7d554d9a4e62a0d6542d78df1c04cd2679e5cc1eb1418afda2c30536d682999fb5158ac898e17eded188046e7abbbaa5f5e324e6a90c16f5690a4e45e4ed944053bca9481b238f8fffc40849e783e53401590f3055cc85677e76caf298cbe16c8a2e33049570808856df72be53f0083e9862dded1bbf80a028d859b7274ad6d299ce8b0c86899a66c7cb096a1b7cb7dd26673061ae6598465bbe3f97215d1a57811575e0608a2f070ce549be4c6cb5f29756fd1cd56f4ea4e54c5bf053675c7a701d07c1f31c3ead11a1b7598c6bb388c82c5acad9ef22190e0b83511a7e2db149e6fdf2eb00232e949dd4653569709ef08efdf0cffe8d0bcceae49332407c5c425f83d1c754a7e3c0f1f6fa25ade8f1036520816c33b1ed7a9afb71b304cb0accd27d3173a563f1d11bce192d6f8aff2faa499eae7de7d1faf0c966ab428a614b9eae968e89867c05abd652a6477c269e0232f0a2debb9410f2a81773fe95e62b926a9e8c2244dd3d823b9fee899277462feb1f09c9a082cc6407f38ee8a356865d4ae6a8e36d1c3bf209e26940311739150603bb5311a302828133cb5d391a1d5d161b25b0b713f55b0c90714ab5e7461b5f7a808a914a3455722cedba7bf4e04ca80e3db351e7e95d4b1ce7ce25e332ec31c7e2c1c1ebb9f7b4f663998973cbeef5d6ef3019b7bcdd466f1e8ae998f427309e15cfae1fb73ac456e06e42efb607e42ff27447f62753dd0b8234042e0220513d892c0a0d23fb958c05fe099a3166322be99c581c38395c5e2eee9b17f9ce59732277c87578fddbf18af0ec704242e59b6982d7224187200843a3772f33546694dba190a9fc72e9b88fcace8af62c378a682547f531edd56ecd199b758e8d2f9876f27af427425d782df6ee989aed7c948376941dd35a4a2ce02bf82dfde3d28836cc221398b6f45db809c1ddd3faa2e611dfdd30ecf5cd769ebf2f7e65311c6d900e8f61ffafd1baaf8f836731539dcf1db4080804593b0477ffc673267cc434d45a9285ec599a574a62a7f64187016b9a5137f080f2a176b4da8820e54f2db9d1cf47d476a9635025fd0027984937d364e24afc4fc719ca50354762e0207658014262f332a645de0d92fdb3b499de271620e0f50a2a3a6c1643c0f89350c4f8eb65c9045185539c54213630c1f41012252eb271361a12a3f3a6879414f0f4bd246f1019c21dc70313c8485a19809d71a5dd1732094897b0e4529cf2baafca45e604cf82117ce0720640134feb2ffd548d0ff273380d64dd931cf57c456f9ff7ee9c46fa57a4a6b5bfcb7072809c0675665ecfca12abe51f80438261cd19ce16dbc6637cee7844005a3f077da5f9eabce7a0d1295921f3dd7dba6ea24828ae9b2e56fe5945135dfb187857778e5ea2e5a007f643a31b701249d6db25c84e09460cbe913162a99a8949fb722ca7121c0a9c7303152e0d1bc0d44a45073cc306b0b318ea819cc58a190017d19c4d0fad94710c5feb94093280489125f711ee97368832015788fd07018eac500b9e8209e48344da84f52b7670ee74c55cf064bae6839fe17da2535996af68bebdcda04d79f66d3038d76d9c526e0ee8517068a2b696d299ecf316f66f5e46b3c7ed3f4c2affbf56e565655bb12274c5ee5602fea94d478fd10f5815579e1f64a61b6a231fe3ff0b5d8e938a66adc9a5802fa0e6e41a5bfc79fe459422712a85febcaaa057df4d1e3e3dded1a05a66c2232f8780b35bc002de1bc23b8d07a8a6779309a3448b7919d0d61499732f16d4208b60ae6495976f352cd5d016443553d8e315b9a73fa2669d7828652a36260648982fc5ef958faf00ad832c73c38b032d57cf53eda9387e4ecd776d3aa672aa79f55c7e7dbbe0406a5bb3030efd49bd6ac4144f7d30a64d7ea739631e5ced431dd90718b995d0360686e942e7e5fad930af22e965699f7e6c63ec4174a7895e819dc4cfdede55ee5cce7efe9e05a42f6f05a776fdc596c3e6f560aaa32e2d36ba90632780ce9e8ddcddafaa3f3c5ddd87ab11b70add67ae56dfc3f4cd7eb54fdbbe8ddb1f3ee0871d09d5a0d2b60e6a29667a3a19cd2b7226624f05995d633b8554fcbccd0021c489ffecca40626e18adee92ad759d54e4873e6777c72bdcb35bcf3d098eea2bde4c3c275809a843bfe7b96299f297e8304c700ba87d75689b99ad0f02ef041097bbb013c2139e31fc164bc2d1e36c3c3f035451ef84114c5996f2f927f12217280b72d52be6c61ce900ad2a3857fad616694bfa161093176c524a15371b6e24cb2f74f5b90c2ccbafda3dc05a55c57dcefef8bd979f489f21c29aea45a536025684d1531c655933cb71fa674dcfa32b2e1f8807d7e0daf8d8b89353fb492ef38d3b7e8e17858dc38b72da5a6ac6f94d645fcd0b69a46d1b50bf1b5011407d6bed548996f7da77606c250ab43390474e3ea1ea07c677969d331c22c53b9128cbec8f62e15a817d2da741072f80304cbcb9b170cc988baaa9106597dedca2646bbebc3f34a2a7293cfbb0e53dd55c88b6d3a828de4d709837572585e8b2984585d0fe0fbb7526538b1195e4aecf650a8d7358ee253f5cbfb762f211891d9c2e2d319cf40cd8fb74cecf8a0867612459e976bd51695ae5057bff71d473f30d14b94dd55336d8f9491cc82431a32e7d04bdaa04333d49b7e389f8192f06086634e1c58ef97f05765101a56f4346b8b1c984dba93b321f39ab7b94c918f0f8c13c71321280828644a1e9c12a32a69fd4ed8a28a8590089d841070ca2bbe98d047ddb3004a51f211664c35025d735230820905c0cbc1e28ff30001423c3ba8f692696254ec81d1d9d7d7abac30b18ed3fbeccf8d3c64e2d084c7510ded110c591bec2d860b5ca0e0a8697f33a4493718e93ef79589251365578266df61884858c52e59276b69af0595057a4aab87d9d512713cf58e32e0bf9f35a463a2c15a6247f6b5ab263c4e721b6c6936c7a877460080c2be631f71cfe732fa4a73c7eccc1421017c867444c546032063cd6f52efbafb334a977a084d07074b00d30621d570d46e6b85c87db0a63706ec08534dec1d3d66a7be15fa2b80cd0d522ccad903259f04c0e97732a7c9ff4628824c05fec56de56d5c2e70784441ef8a705e48f2bb68112c6ac5153590cc26fc59c67c5867dc425aab054dfbd12dcdf9b675bc053db219988df9b6f80902ef12a00999e2d79938eb6eb8bb1d4286904ffeb9660a6f0e00935a11884d60753f09dda8264c4d7b64042b96f7185db362c8923155fd78c0457c71aaa7033608120764320257964079d09e67940beb2528c3b22abe8c118bfafab98ca4efe190f7a67fb8d3561b4a820473cab03f3482045048a1fe5d13722157a4bc7edc39ffe8d17c4a66fe4f5c1479f34a2f35bb77418d43b7188acb7eb9520ff972208fa2a5318fd62cc9e5f471ae9c015f65ff727352057122a7386e657f98b7b9715cd2523359146f88b553e24545542a15d404b98a399395af8aa8a9a23f38d18e13c8772f7851c185e918d45400da69914a49a780cf97dffcf5581bfb19333d9ef6820e7dd10878cd77affd57d412c396f8a42f56f5a5295104f2c615a4654e10a7a3ee97bc08c8a1b200b17e99e015927710b987b1cb5998aed9d087794e25e085842dd0c2d6d79e3b7728d1ec177a3a96b98ee101c19c12ea3bd40fb32dbc58fb42e618e9204edd2f6651ec8e3c85370908fc4a0d115563875870683c83c3ed4bf81170432c4f1b2664d2e010353db1110d268c85db51c27a8f7862181aba3cfcd601327cdfb397f9d786c8ee25893ef70cbf2f7988ceeb82bd505b88b4eaa1f10080c325c9f7aaac510b4f1a8e8be2f2a07356e78e0089a80d72e35491317f7dbd7a7b329c3bc02972ae4b41f5976fbdb47c8679ecfa926acbd2d306d226d9cf331c23195cafc3f2ef54219b81bb5c84a74b593a3d84d305c50ccc227a6846495d0f0368a70ed81a85298342eee6a3be996169c207343288aa391ced55efb56941de3304c2157ee5a8c4c03088eab550959efe25ba125c5c0470bb44d053312407f0f26c05a81660a62fa6e948366da3fdf2d146429f4846b54e71572ba4a3d7cd46dd1d471c2ac6b89fa2aefbe2086ab3e0aaa108a4689a85c197b69a713fa85fe01863ef9b94e269c6f1b490bc42c1a7f6934e22caea54a5b22212d5b28579462e9f1099347cae9739f686e0f4d4e66220031e930679a4ba5ca7c3beb06df9fd1e39e12da760005baf1acd4a3d1f0783b3f2cda7c43fcd318f4f8840e717fe0db6d4fca3f57f521c89d88905aa015b2e7c26cd3e0d0c227cd207b31075264dafd36e18fa9e8f09daa031cd2a32cb25746eafa30b8eee5417a952fefcf83ebf81f02987c33f6424f3a63bf05206ae2a786b77f00c457047bcbcc3f41fed5be91a06d7e3065c796a8daaa04547a7ccfff1e049f4282a136c3cbbc5a66380cd8f9defe444207e96273d2bd0f86ae1b5c3dcbb776bff2d20a33c682a34582d000c7de32e85afffa6d4a9454533d7209eabfcf58e641a6f9c8d965a334a33e3988f3fa1938d07ab98a7759d2b2622a716b1cc3942902fe5c54f3d72cd37eee6eb89d67cf5069a22ece2608019ded8d14aad22b0dc6dcff197ddf008f9520faa1f102bdeb2599a0a8309c5a34b2185c2b20325e2ba7f399583b29ca4f334e6b2351898d783dff398b4c718f11c47ea5931c150e871e70c1f0910a2a7f9c29a30404bd8df7e356bf7cf6b1f14931b0fb94e2bb1885d71c14a204471b9b9f5d330355aa09a19f33428f5d65e9611fbb313b8a105d80249556b18ec145d0746ca4bdb5e3fd74ae524e4d2b01eca8bd7fb3b1b7efa32e78c654295c7e9ac9aa549d4107e825423086a24b2dba16331c1ff953dd3340e768c3b3843f571686645f6715836789290759013d645555e0d1af9388c840bb0974d12bb33c1023cf800d18dda2c3ef7a8ad31a12335e6e3f33710baf7e46a43f49f4955ae2e4180b8e5de217a79b26191bc073d92e4e18049b881634fc818ec43a1e55340268ea45a3b2d8efdc5dff2f791a75ca529b9e81bca37dcf2e100dab6c3e86e75b2950029ad6108b66a3055644a470def541b

def shrink (n P : Nat) := let g:=n.gcd P; if g=1 then n else g
def splitGuess (g : Nat) :=
  let g:=shrink g p9
  let g:=if g≤131072 then g else shrink g p12
  let g:=if g≤131072 then g else shrink g p15
  let g:=if g≤131072 then g else shrink g h1
  let g:=if g≤131072 then g else shrink g h2
  let g:=if g≤131072 then g else shrink g h3
  let g:=if g≤131072 then g else shrink g h4
  faster g
def choose (n : Nat) :=
 if n%2=0 then 2 else if n≤262144 then faster n else if 17179869184<n then faster n else
 let p:=if n≤16777216 then p12 else if n≤1073741824 then p15 else p17
 let g:=n.gcd p
 if g=1 then n else splitGuess g
def factorList (n : Nat) : Nat → List Nat
  | 0 => []
  | f+1 => if n < 2 then [] else let p := choose n; p :: factorList (n/p) f
def divisorSumPower (n e : Nat) : Nat :=
  let fs := factorList n n
  ((fs.dedup).map (fun p => geom p (e * fs.count p))).prod
def evalStep (n : Nat) := if n=0 then 0 else 4*n+1-divisorSumPower (2*n) 1
def stopsWithin (x : Nat) : Nat → Bool
 | 0 => x ≤ 2
 | k+1 => x ≤ 2 || x%3 == 0 ||
     (k≥2 && !mayShape x && !mayReset x) ||
     stopsWithin (evalStep x) k

def checkShape (r u v : Nat) :=
  let n := u*r*r
  n ≤ 2 || n == 1682 || n == 7678441 || n % 3 == 0 ||
    stopsWithin (4*n+1-(4*u-1)*v) 5
def checkPowersOfTwo (r u v fuel : Nat) : Bool :=
  match fuel with
  | 0 => true
  | f+1 => if u*r*r > 15742220288 then true else checkShape r u v && checkPowersOfTwo r (2*u) v f
def checkOddRoot (i : Nat) := let r := 2*i+1; checkPowersOfTwo r 1 (divisorSumPower r 2) 35
def checkRootBlock (lo : Nat) : Nat → Bool
 | 0 => true
 | k+1 => checkOddRoot lo && checkRootBlock (lo+1) k
end A394543Check

namespace A394543Check
open A394543Arithmetic A394543FactorBounds Finset FirstStarterOrbit OMA.S_oeis_a394543

private theorem shrink_spec {n : Nat} (hn : 1<n) (P : Nat) :
    1 < shrink n P ∧ shrink n P ∣ n := by
  unfold shrink
  dsimp only
  split
  · exact ⟨hn,dvd_refl _⟩
  · have := Nat.gcd_pos_of_pos_left P (by omega : 0<n)
    exact ⟨by omega,Nat.gcd_dvd_left _ _⟩

private theorem guarded {m n : Nat} (h : 1 < m ∧ m ∣ n) (p : Nat) :
    let z := if m ≤ 131072 then m else shrink m p
    1 < z ∧ z ∣ n := by
  dsimp only
  split
  · exact h
  · have hh := shrink_spec h.1 p
    exact ⟨hh.1,hh.2.trans h.2⟩

private theorem split_spec {g : Nat} (hg : 1<g) : (splitGuess g).Prime ∧ splitGuess g ∣ g := by
  have h := shrink_spec hg p9
  have a := guarded h p12
  have b := guarded a p15
  have c := guarded b h1
  have d := guarded c h2
  have e := guarded d h3
  have f := guarded e h4
  unfold splitGuess
  dsimp only at f ⊢
  rw [faster_eq]
  exact ⟨Nat.minFac_prime (by have := f.1; omega), (Nat.minFac_dvd _).trans f.2⟩

private theorem handle_bound {n L P : Nat} (hn : 2≤n) (bound : n≤L^2) (cover : coverage base L P) :
    let g := n.gcd P
    let p := if g=1 then n else splitGuess g
    p.Prime ∧ p∣n := by
  dsimp only
  split
  · rename_i hg
    have h := minFac_from_gcd hn bound cover
    rw [if_pos hg] at h
    exact ⟨h ▸ Nat.minFac_prime (by omega),dvd_refl _⟩
  · have gp := Nat.gcd_pos_of_pos_left P (by omega : 0<n)
    have h := split_spec (g:=n.gcd P) (by omega)
    exact ⟨h.1,h.2.trans (Nat.gcd_dvd_left _ _)⟩

theorem choose_spec {n : Nat} (hn : 2 ≤ n) : (choose n).Prime ∧ choose n ∣ n := by
  unfold choose
  split
  · exact ⟨Nat.prime_two,Nat.dvd_of_mod_eq_zero (by assumption)⟩
  split
  · rw [faster_eq]; exact ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _⟩
  split
  · rw [faster_eq]; exact ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _⟩
  dsimp only
  split
  · exact handle_bound hn (by omega) c12
  split
  · exact handle_bound hn (by omega) c15
  · exact handle_bound hn (by omega) c17

theorem factorList_perm {n f : Nat} (hf : n ≤ f) : (factorList n f).Perm n.primeFactorsList := by
  induction f generalizing n with
  | zero => have hn : n=0 := by omega
            simp [hn,factorList]
  | succ f ih =>
    by_cases hn : n<2
    · interval_cases n <;> simp [factorList]
    · rw [factorList,if_neg hn]
      dsimp only
      let p := choose n
      have hp := choose_spec (by omega : 2≤n)
      have hd : n/p < n := Nat.div_lt_self (by omega) hp.1.one_lt
      have he : p*(n/p)=n := Nat.mul_div_cancel' hp.2
      have hnq : n/p ≠ 0 := by intro h; rw [h,Nat.mul_zero] at he; omega
      have perm := Nat.perm_primeFactorsList_mul hp.1.ne_zero hnq
      rw [he, Nat.primeFactorsList_prime hp.1] at perm
      exact ((ih (show n/p ≤ f by omega)).cons p).trans perm.symm

theorem divisorSumPower_eq {n e : Nat} (hn : n≠0) (he : e≠0) : divisorSumPower n e = (n^e).divisors.sum id := by
  have h := factorList_perm (le_refl n)
  unfold divisorSumPower
  rw [← List.prod_toFinset _ (List.nodup_dedup _)]
  change _ = ∑ i ∈ (n^e).divisors, i
  rw [Nat.sum_divisors (pow_ne_zero _ hn), Nat.primeFactors_pow _ he, Nat.factorization_pow]
  have hset : (factorList n n).dedup.toFinset = n.primeFactors := by
    rw [← Nat.toFinset_factors]; ext p; simpa using h.mem_iff (a:=p)
  rw [hset]
  apply Finset.prod_congr rfl
  intro p _
  simp [geom_sum,h.count_eq p,Nat.primeFactorsList_count_eq]

theorem evalStep_eq (n : Nat) : evalStep n = step n := by
  by_cases h : n=0
  · simp [evalStep,step,h]
  · simp [evalStep,step,divisorSumPower_eq (by omega : 2*n≠0) (by decide : 1≠0),h]

end A394543Check

namespace A394543Check
open A394543Arithmetic FirstStarterOrbit OMA.S_oeis_a394543

private theorem bitShapes (M mask : Nat) (hm : 0 < M)
  (h : ∀ i : Fin M, mask.testBit ((i.val^2)%M) = true ∧
                   mask.testBit ((2*i.val^2)%M) = true)
  {x : Nat} (hx : SquareShape x) : mask.testBit (x%M) = true := by
  obtain ⟨t,ht⟩ := hx
  have hh := h ⟨t%M,Nat.mod_lt _ hm⟩
  simp only at hh
  have h1 : (t%M)^2 %M = t^2 %M := by simp [pow_two,Nat.mul_mod_mod,Nat.mod_mul_mod]
  have h2 : 2*(t%M)^2 %M = 2*t^2 %M :=
    (Nat.ModEq.refl 2 |>.mul ((Nat.mod_modEq t M).pow 2))
  rcases ht with rfl|rfl
  · exact h1 ▸ hh.1
  · exact h2 ▸ hh.2

theorem mayShape_yes {x : Nat} (hs : SquareShape x) : mayShape x = true := by
  unfold mayShape
  simp only [Bool.and_eq_true]
  exact ⟨⟨bitShapes 128 _ (by decide) (by decide +kernel) hs,
           bitShapes 63 _ (by decide) (by decide +kernel) hs⟩,
           bitShapes 65 _ (by decide) (by decide +kernel) hs⟩

theorem mayReset_yes {x : Nat} (hr : ResetStarter x) : mayReset x = true := by
  obtain ⟨hm,⟨k,m,⟨j,hj⟩,hk⟩,_⟩ := hr
  simp only [mayReset, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  refine ⟨⟨⟨⟨hm,?_⟩,?_⟩,?_⟩,?_⟩ <;> clear hm <;> subst x <;> subst m <;>
    (rcases k with _|k <;> [omega; skip]) <;>
    (rcases k with _|k <;> [omega; skip]) <;>
    (rcases k with _|k <;> [omega; skip]) <;>
    rw [show 2*(k+1+1+1)+1=7+(2*k) by omega,pow_add] <;>
    rw [show 2^7*2^(2*k)*(2*j+1) = 128*(2^(2*k)*(2*j+1)) by ring] <;> omega

private theorem resetEven {x : Nat} (hr : ResetStarter x) : Even x := by
  obtain ⟨k,m,_,h⟩ := hr.2.1
  rw [h,pow_succ]; apply even_iff_two_dvd.mpr; use 2^(2*k)*m; ring

theorem stopsWithin_sound {x k : Nat} (h : stopsWithin x k = true) : step^[k] x ≤ 2 := by
  induction k generalizing x with
  | zero => simpa [stopsWithin] using h
  | succ k ih =>
    simp only [stopsWithin,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,beq_iff_eq] at h
    rcases h with (((h|h)|h)|h)
    · exact terminal_iterates h _
    · rw [Function.iterate_succ_apply]
      exact terminal_iterates ((triple_stops (Nat.dvd_of_mod_eq_zero h)).trans (by decide)) _
    · have not3 : step^[3] x ≤ 2 := by
        by_contra! hx
        rcases reset_in_two hx with hh|hh
        · simp [mayReset_yes hh] at h
        · have hx1 : 0<step x := by
            by_contra! hz
            have hz' : step x ≤ 2 := by omega
            have := terminal_iterates hz' 2
            rw [← Function.iterate_succ_apply] at this
            exact (Nat.not_lt_of_ge this) hx
          simp [mayShape_yes (square_of_even_successor hx1 (resetEven hh))] at h
      have := terminal_iterates not3 (k+1-3)
      rw [← Function.iterate_add_apply,show k+1-3+3=k+1 by omega] at this
      exact this
    · rw [Function.iterate_succ_apply]
      apply ih
      rwa [evalStep_eq] at h
end A394543Check

namespace A394543Check
open FirstStarterOrbit OMA.S_oeis_a394543 A394543Arithmetic Finset
theorem formula {r : Nat} (hr : Odd r) (a : Nat) :
    step (2^a*r*r) = 4*(2^a*r*r)+1-(4*2^a-1)*divisorSumPower r 2 := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  have nz : 2^a*r*r ≠ 0 := by positivity
  have hc : Nat.Coprime 2 r := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro hd; exact (Nat.not_even_iff_odd.mpr hr) (even_iff_two_dvd.mpr hd))
  have d : (2^(a+1)).divisors.sum id = 4*2^a-1 := by
    change (∑ i ∈ (2^(a+1)).divisors, i) = _
    rw [Nat.sum_divisors_prime_pow Nat.prime_two]
    have h : (∑ i ∈ range (a+1+1), (2:Nat)^i)+1 = 2^(a+1+1) := by
      simpa using geom_sum_mul_add (1:Nat) (a+1+1)
    simp only [pow_succ] at h
    omega
  rw [step,if_neg nz,show 2*(2^a*r*r)=2^(a+1)*r^2 by ring]
  change _ - (∑ i ∈ (2^(a+1)*r^2).divisors, i) = _
  rw [((hc.pow_left _).pow_right _).sum_divisors_mul]
  change _ - (2^(a+1)).divisors.sum id * (r^2).divisors.sum id = _
  rw [d,divisorSumPower_eq hr0 (by decide : 2≠0)]

theorem shape_sound {r a : Nat} (hr : Odd r)
    (h : checkShape r (2^a) (divisorSumPower r 2) = true) :
    step^[6] (2^a*r*r) ≤ 2 ∨ 2^a*r*r=1682 ∨ 2^a*r*r=7678441 := by
  simp only [checkShape,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  rcases h with ((((h|h)|h)|h)|h)
  · exact Or.inl (terminal_iterates h _)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · left; rw [show 6=5+1 by decide,Function.iterate_succ_apply]
    exact terminal_iterates (le_trans (triple_stops (Nat.dvd_of_mod_eq_zero h)) (by decide)) _
  · left; rw [show 6=5+1 by decide,Function.iterate_succ_apply,formula hr]
    exact stopsWithin_sound h

theorem powers_sound {r u v fuel a : Nat} (hf : a < fuel) (hb : u*2^a*r*r ≤ 15742220288)
    (h : checkPowersOfTwo r u v fuel = true) : checkShape r (u*2^a) v = true := by
  induction fuel generalizing u a with
  | zero => omega
  | succ fuel ih =>
    have hle : u*r*r ≤ 15742220288 := by
      have := Nat.one_le_two_pow (n:=a)
      nlinarith [Nat.mul_le_mul_right (u*r*r) this]
    simp only [checkPowersOfTwo, show ¬u*r*r>15742220288 by omega, ↓reduceIte,Bool.and_eq_true] at h
    cases a with
    | zero => simpa using h.1
    | succ a =>
      have eq : u*2^(a+1)=(2*u)*2^a := by ring
      rw [eq] at hb ⊢
      exact ih (by omega) hb h.2

theorem block_sound {lo width i : Nat} (left : lo ≤ i) (right : i < lo+width)
    (h : checkRootBlock lo width = true) : checkOddRoot i = true := by
  induction width generalizing lo with
  | zero => omega
  | succ k ih =>
    simp only [checkRootBlock,Bool.and_eq_true] at h
    by_cases e : i=lo
    · exact e ▸ h.1
    · exact ih (by omega : lo + 1 ≤ i) (by omega) h.2

def Listed (x : Nat) := step^[6] x ≤ 2 ∨ x=1682 ∨ x=7678441

theorem finish_shape (tab : ∀ i < 62734, checkOddRoot i = true) {x : Nat}
    (hx : x ≤ 15742220288) (hs : SquareShape x) : Listed x := by
  by_cases hz : x=0
  · subst x; exact Or.inl (terminal_iterates (by decide : 0≤2) _)
  obtain ⟨t, ht⟩ := hs
  have ht0 : t≠0 := by rintro rfl; simp_all
  obtain ⟨j,r,hr,htr⟩ := Nat.exists_eq_two_pow_mul_odd ht0
  obtain ⟨a,ha⟩ : ∃ a : Nat, x=2^a*r*r := by
    rcases ht with ht|ht
    · exact ⟨j+j,by rw [ht,htr,pow_add]; ring⟩
    · exact ⟨(j+j)+1,by rw [ht,htr,pow_succ 2 (j+j),pow_add]; ring⟩
  rw [ha] at hx ⊢
  obtain ⟨i, hi⟩ := hr
  have hrr : r≥1 := by omega
  have hpow : 1≤2^a := Nat.one_le_two_pow
  have h1 := Nat.mul_le_mul_left (2^a*r) hrr
  have h2 := Nat.mul_le_mul_left (2^a) hrr
  have h3 := Nat.mul_le_mul_right (r*r) hpow
  have il : i<62734 := by nlinarith
  have al : a<35 := by
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0<2) bad
    norm_num at this
    nlinarith
  have hh := tab i il
  have er : 2*i+1=r := by omega
  change checkPowersOfTwo (2*i+1) 1 (divisorSumPower (2*i+1) 2) 35 = true at hh
  rw [er] at hh
  apply shape_sound (show Odd r from ⟨i,hi⟩)
  simpa using powers_sound al (by simpa using hx : 1*2^a*r*r≤15742220288) hh
end A394543Check

namespace A394543Check
open FirstStarterOrbit OMA.S_oeis_a394543 A394543Arithmetic
private theorem walks (k n : Nat) : evalStep^[k] n = step^[k] n := by
  have he : evalStep=step := funext evalStep_eq
  rw [he]

private theorem sample8 : HasLifetime 15742220288 8 := by
  have h7 : 2 < step^[7] 15742220288 := by rw [← walks]; decide +kernel
  refine ⟨by decide,?_,?_⟩
  · change step^[8] 15742220288 ≤ 2
    rw [← walks]; decide +kernel
  · intro j hj
    by_contra! h
    change step^[j] 15742220288 ≤ 2 at hj
    have := terminal_iterates hj (7-j)
    rw [← Function.iterate_add_apply,show 7-j+j=7 by omega] at this
    omega

private theorem twoPowerStep (k : Nat) : step (2^k) = 2 := by
  rw [step,if_neg (pow_ne_zero _ (by decide)), ← pow_succ']
  change 4*2^k+1-(∑ i ∈ (2^(k+1)).divisors, i)=2
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  have h : (∑ i ∈ Finset.range (k+1+1), (2:Nat)^i)+1=2^(k+1+1) := by
    simpa using geom_sum_mul_add (1:Nat) (k+1+1)
  simp only [pow_succ] at h
  omega

private theorem neverPower {n : Nat} (life : HasLifetime n 8) (dead : step^[8] n=0) :
    ¬∃ t k, step^[t] n = 2^k := by
  rintro ⟨t,k,ht⟩
  by_cases h : 8≤t
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm 8,Function.iterate_add_apply,dead] at ht
    have hzero : step^[d] 0 = 0 := by
      clear ht h
      induction d with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply',ih]; decide
    rw [hzero] at ht
    exact (pow_ne_zero k (by decide : (2:Nat)≠0)) ht.symm
  · have he : step^[t+1] n = 2 := by
      rw [Function.iterate_succ_apply',ht,twoPowerStep]
    have hle := life.2.2 (show step^[t+1] n ≤ 2 by omega)
    have heq : t+1=8 := by omega
    rw [heq,dead] at he; contradiction

theorem closing (table : ∀ i < 62734, checkOddRoot i = true) :
    ¬(∀ time x : Nat, IsLeast {n | HasLifetime n time} x →
      ∃ t k : Nat, (step^[t]) x = 2^k) := by
  classical
  intro conjecture
  have ex : ∃ n, HasLifetime n 8 := ⟨_, sample8⟩
  let x := Nat.find ex
  have life : HasLifetime x 8 := Nat.find_spec ex
  have hx : x≤15742220288 := Nat.find_min' ex sample8
  have hxleast : IsLeast {n | HasLifetime n 8} x :=
    ⟨life,fun _ h => Nat.find_min' ex h⟩
  have active (k : Nat) (hk : k<8) : 2<step^[k] x := by
    by_contra! h; exact (Nat.not_le_of_lt hk) (life.2.2 h)
  have exclude (hs : SquareShape x) : False := by
    rcases finish_shape table hx hs with stopped|h|h
    · exact (Nat.not_le_of_lt (active 6 (by decide))) stopped
    · have hh := active 7 (by decide)
      rw [h,← walks] at hh
      exact (by decide +kernel : ¬ 2<evalStep^[7] 1682) hh
    · have hh := active 7 (by decide)
      rw [h,← walks] at hh
      exact (by decide +kernel : ¬ 2<evalStep^[7] 7678441) hh
  rcases square_in_two (active 4 (by decide)) with h|hs
  · exact exclude h
  have xa := active 0 (by decide)
  change 2<x at xa
  have hb : step x ≤ 15742220288 := by have := step_le_sub_two xa; omega
  rcases finish_shape table hb hs with h|h|h
  · exact (Nat.not_le_of_lt (active 7 (by decide))) ((Function.iterate_succ_apply step 6 x) ▸ h)
  · apply exclude; apply square_of_even_successor
    · omega
    · rw [h]; decide
  · have he : step^[8] x=0 := by
      rw [show 8=7+1 by decide,Function.iterate_succ_apply,h,← walks]
      decide +kernel
    exact neverPower life he (conjecture 8 x hxleast)
end A394543Check

namespace A394543Check
def checkRootTree (lo : Nat) : Nat → Bool
 | 0 => checkRootBlock lo 512
 | k+1 => checkRootTree lo k && checkRootTree (lo+512*2^k) k
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_0 : checkRootTree 0 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_1 : checkRootTree 512 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_2 : checkRootTree 1024 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_3 : checkRootTree 1536 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_4 : checkRootTree 2048 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_5 : checkRootTree 2560 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_6 : checkRootTree 3072 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_7 : checkRootTree 3584 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_8 : checkRootTree 4096 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_9 : checkRootTree 4608 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_10 : checkRootTree 5120 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_11 : checkRootTree 5632 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_12 : checkRootTree 6144 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_13 : checkRootTree 6656 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_14 : checkRootTree 7168 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_15 : checkRootTree 7680 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_16 : checkRootTree 8192 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_17 : checkRootTree 8704 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_18 : checkRootTree 9216 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_19 : checkRootTree 9728 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_20 : checkRootTree 10240 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_21 : checkRootTree 10752 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_22 : checkRootTree 11264 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_23 : checkRootTree 11776 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_24 : checkRootTree 12288 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_25 : checkRootTree 12800 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_26 : checkRootTree 13312 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_27 : checkRootTree 13824 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_28 : checkRootTree 14336 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_29 : checkRootTree 14848 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_30 : checkRootTree 15360 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_31 : checkRootTree 15872 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_32 : checkRootTree 16384 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_33 : checkRootTree 16896 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_34 : checkRootTree 17408 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_35 : checkRootTree 17920 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_36 : checkRootTree 18432 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_37 : checkRootTree 18944 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_38 : checkRootTree 19456 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_39 : checkRootTree 19968 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_40 : checkRootTree 20480 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_41 : checkRootTree 20992 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_42 : checkRootTree 21504 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_43 : checkRootTree 22016 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_44 : checkRootTree 22528 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_45 : checkRootTree 23040 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_46 : checkRootTree 23552 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_47 : checkRootTree 24064 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_48 : checkRootTree 24576 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_49 : checkRootTree 25088 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_50 : checkRootTree 25600 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_51 : checkRootTree 26112 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_52 : checkRootTree 26624 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_53 : checkRootTree 27136 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_54 : checkRootTree 27648 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_55 : checkRootTree 28160 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_56 : checkRootTree 28672 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_57 : checkRootTree 29184 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_58 : checkRootTree 29696 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_59 : checkRootTree 30208 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_60 : checkRootTree 30720 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_61 : checkRootTree 31232 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_62 : checkRootTree 31744 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_63 : checkRootTree 32256 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_64 : checkRootTree 32768 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_65 : checkRootTree 33280 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_66 : checkRootTree 33792 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_67 : checkRootTree 34304 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_68 : checkRootTree 34816 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_69 : checkRootTree 35328 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_70 : checkRootTree 35840 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_71 : checkRootTree 36352 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_72 : checkRootTree 36864 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_73 : checkRootTree 37376 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_74 : checkRootTree 37888 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_75 : checkRootTree 38400 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_76 : checkRootTree 38912 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_77 : checkRootTree 39424 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_78 : checkRootTree 39936 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_79 : checkRootTree 40448 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_80 : checkRootTree 40960 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_81 : checkRootTree 41472 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_82 : checkRootTree 41984 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_83 : checkRootTree 42496 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_84 : checkRootTree 43008 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_85 : checkRootTree 43520 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_86 : checkRootTree 44032 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_87 : checkRootTree 44544 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_88 : checkRootTree 45056 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_89 : checkRootTree 45568 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_90 : checkRootTree 46080 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_91 : checkRootTree 46592 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_92 : checkRootTree 47104 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_93 : checkRootTree 47616 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_94 : checkRootTree 48128 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_95 : checkRootTree 48640 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_96 : checkRootTree 49152 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_97 : checkRootTree 49664 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_98 : checkRootTree 50176 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_99 : checkRootTree 50688 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_100 : checkRootTree 51200 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_101 : checkRootTree 51712 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_102 : checkRootTree 52224 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_103 : checkRootTree 52736 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_104 : checkRootTree 53248 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_105 : checkRootTree 53760 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_106 : checkRootTree 54272 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_107 : checkRootTree 54784 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_108 : checkRootTree 55296 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_109 : checkRootTree 55808 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_110 : checkRootTree 56320 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_111 : checkRootTree 56832 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_112 : checkRootTree 57344 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_113 : checkRootTree 57856 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_114 : checkRootTree 58368 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_115 : checkRootTree 58880 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_116 : checkRootTree 59392 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_117 : checkRootTree 59904 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_118 : checkRootTree 60416 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_119 : checkRootTree 60928 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_120 : checkRootTree 61440 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_121 : checkRootTree 61952 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_122 : checkRootTree 62464 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_123 : checkRootTree 62976 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_124 : checkRootTree 63488 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_125 : checkRootTree 64000 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_126 : checkRootTree 64512 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b0_127 : checkRootTree 65024 0 = true := by decide +kernel
theorem b1_0 : checkRootTree 0 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_0, b0_1⟩
theorem b1_1 : checkRootTree 1024 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_2, b0_3⟩
theorem b1_2 : checkRootTree 2048 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_4, b0_5⟩
theorem b1_3 : checkRootTree 3072 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_6, b0_7⟩
theorem b1_4 : checkRootTree 4096 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_8, b0_9⟩
theorem b1_5 : checkRootTree 5120 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_10, b0_11⟩
theorem b1_6 : checkRootTree 6144 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_12, b0_13⟩
theorem b1_7 : checkRootTree 7168 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_14, b0_15⟩
theorem b1_8 : checkRootTree 8192 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_16, b0_17⟩
theorem b1_9 : checkRootTree 9216 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_18, b0_19⟩
theorem b1_10 : checkRootTree 10240 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_20, b0_21⟩
theorem b1_11 : checkRootTree 11264 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_22, b0_23⟩
theorem b1_12 : checkRootTree 12288 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_24, b0_25⟩
theorem b1_13 : checkRootTree 13312 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_26, b0_27⟩
theorem b1_14 : checkRootTree 14336 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_28, b0_29⟩
theorem b1_15 : checkRootTree 15360 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_30, b0_31⟩
theorem b1_16 : checkRootTree 16384 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_32, b0_33⟩
theorem b1_17 : checkRootTree 17408 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_34, b0_35⟩
theorem b1_18 : checkRootTree 18432 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_36, b0_37⟩
theorem b1_19 : checkRootTree 19456 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_38, b0_39⟩
theorem b1_20 : checkRootTree 20480 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_40, b0_41⟩
theorem b1_21 : checkRootTree 21504 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_42, b0_43⟩
theorem b1_22 : checkRootTree 22528 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_44, b0_45⟩
theorem b1_23 : checkRootTree 23552 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_46, b0_47⟩
theorem b1_24 : checkRootTree 24576 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_48, b0_49⟩
theorem b1_25 : checkRootTree 25600 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_50, b0_51⟩
theorem b1_26 : checkRootTree 26624 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_52, b0_53⟩
theorem b1_27 : checkRootTree 27648 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_54, b0_55⟩
theorem b1_28 : checkRootTree 28672 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_56, b0_57⟩
theorem b1_29 : checkRootTree 29696 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_58, b0_59⟩
theorem b1_30 : checkRootTree 30720 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_60, b0_61⟩
theorem b1_31 : checkRootTree 31744 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_62, b0_63⟩
theorem b1_32 : checkRootTree 32768 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_64, b0_65⟩
theorem b1_33 : checkRootTree 33792 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_66, b0_67⟩
theorem b1_34 : checkRootTree 34816 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_68, b0_69⟩
theorem b1_35 : checkRootTree 35840 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_70, b0_71⟩
theorem b1_36 : checkRootTree 36864 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_72, b0_73⟩
theorem b1_37 : checkRootTree 37888 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_74, b0_75⟩
theorem b1_38 : checkRootTree 38912 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_76, b0_77⟩
theorem b1_39 : checkRootTree 39936 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_78, b0_79⟩
theorem b1_40 : checkRootTree 40960 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_80, b0_81⟩
theorem b1_41 : checkRootTree 41984 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_82, b0_83⟩
theorem b1_42 : checkRootTree 43008 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_84, b0_85⟩
theorem b1_43 : checkRootTree 44032 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_86, b0_87⟩
theorem b1_44 : checkRootTree 45056 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_88, b0_89⟩
theorem b1_45 : checkRootTree 46080 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_90, b0_91⟩
theorem b1_46 : checkRootTree 47104 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_92, b0_93⟩
theorem b1_47 : checkRootTree 48128 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_94, b0_95⟩
theorem b1_48 : checkRootTree 49152 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_96, b0_97⟩
theorem b1_49 : checkRootTree 50176 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_98, b0_99⟩
theorem b1_50 : checkRootTree 51200 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_100, b0_101⟩
theorem b1_51 : checkRootTree 52224 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_102, b0_103⟩
theorem b1_52 : checkRootTree 53248 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_104, b0_105⟩
theorem b1_53 : checkRootTree 54272 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_106, b0_107⟩
theorem b1_54 : checkRootTree 55296 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_108, b0_109⟩
theorem b1_55 : checkRootTree 56320 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_110, b0_111⟩
theorem b1_56 : checkRootTree 57344 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_112, b0_113⟩
theorem b1_57 : checkRootTree 58368 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_114, b0_115⟩
theorem b1_58 : checkRootTree 59392 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_116, b0_117⟩
theorem b1_59 : checkRootTree 60416 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_118, b0_119⟩
theorem b1_60 : checkRootTree 61440 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_120, b0_121⟩
theorem b1_61 : checkRootTree 62464 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_122, b0_123⟩
theorem b1_62 : checkRootTree 63488 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_124, b0_125⟩
theorem b1_63 : checkRootTree 64512 1 = true := Bool.and_eq_true_iff.mpr ⟨b0_126, b0_127⟩
theorem b2_0 : checkRootTree 0 2 = true := Bool.and_eq_true_iff.mpr ⟨b1_0, b1_1⟩
theorem b2_1 : checkRootTree 2048 2 = true := Bool.and_eq_true_iff.mpr ⟨b1_2, b1_3⟩
theorem b2_2 : checkRootTree 4096 2 = true := Bool.and_eq_true_iff.mpr ⟨b1_4, b1_5⟩
theorem b2_3 : checkRootTree 6144 2 = true := Bool.and_eq_true_iff.mpr ⟨b1_6, b1_7⟩
theorem b2_4 : checkRootTree 8192 2 = true := Bool.and_eq_true_iff.mpr ⟨b1_8, b1_9⟩
theorem b2_5 : checkRootTree 10240 2 = true := Bool.and_eq_true_iff.mpr ⟨b1_10, b1_11⟩
theorem b2_6 : checkRootTree 12288 2 = true := Bool.and_eq_true_iff.mpr ⟨b1_12, b1_13⟩
theorem b2_7 : checkRootTree 14336 2 = true := Bool.and_eq_true_iff.mpr ⟨b1_14, b1_15⟩
theorem b2_8 : checkRootTree 16384 2 = true := Bool.and_eq_true_iff.mpr ⟨b1_16, b1_17⟩
theorem b2_9 : checkRootTree 18432 2 = true := Bool.and_eq_true_iff.mpr ⟨b1_18, b1_19⟩
theorem b2_10 : checkRootTree 20480 2 = true := Bool.and_eq_true_iff.mpr ⟨b1_20, b1_21⟩
theorem b2_11 : checkRootTree 22528 2 = true := Bool.and_eq_true_iff.mpr ⟨b1_22, b1_23⟩
theorem b2_12 : checkRootTree 24576 2 = true := Bool.and_eq_true_iff.mpr ⟨b1_24, b1_25⟩
theorem b2_13 : checkRootTree 26624 2 = true := Bool.and_eq_true_iff.mpr ⟨b1_26, b1_27⟩
theorem b2_14 : checkRootTree 28672 2 = true := Bool.and_eq_true_iff.mpr ⟨b1_28, b1_29⟩
theorem b2_15 : checkRootTree 30720 2 = true := Bool.and_eq_true_iff.mpr ⟨b1_30, b1_31⟩
theorem b2_16 : checkRootTree 32768 2 = true := Bool.and_eq_true_iff.mpr ⟨b1_32, b1_33⟩
theorem b2_17 : checkRootTree 34816 2 = true := Bool.and_eq_true_iff.mpr ⟨b1_34, b1_35⟩
theorem b2_18 : checkRootTree 36864 2 = true := Bool.and_eq_true_iff.mpr ⟨b1_36, b1_37⟩
theorem b2_19 : checkRootTree 38912 2 = true := Bool.and_eq_true_iff.mpr ⟨b1_38, b1_39⟩
theorem b2_20 : checkRootTree 40960 2 = true := Bool.and_eq_true_iff.mpr ⟨b1_40, b1_41⟩
theorem b2_21 : checkRootTree 43008 2 = true := Bool.and_eq_true_iff.mpr ⟨b1_42, b1_43⟩
theorem b2_22 : checkRootTree 45056 2 = true := Bool.and_eq_true_iff.mpr ⟨b1_44, b1_45⟩
theorem b2_23 : checkRootTree 47104 2 = true := Bool.and_eq_true_iff.mpr ⟨b1_46, b1_47⟩
theorem b2_24 : checkRootTree 49152 2 = true := Bool.and_eq_true_iff.mpr ⟨b1_48, b1_49⟩
theorem b2_25 : checkRootTree 51200 2 = true := Bool.and_eq_true_iff.mpr ⟨b1_50, b1_51⟩
theorem b2_26 : checkRootTree 53248 2 = true := Bool.and_eq_true_iff.mpr ⟨b1_52, b1_53⟩
theorem b2_27 : checkRootTree 55296 2 = true := Bool.and_eq_true_iff.mpr ⟨b1_54, b1_55⟩
theorem b2_28 : checkRootTree 57344 2 = true := Bool.and_eq_true_iff.mpr ⟨b1_56, b1_57⟩
theorem b2_29 : checkRootTree 59392 2 = true := Bool.and_eq_true_iff.mpr ⟨b1_58, b1_59⟩
theorem b2_30 : checkRootTree 61440 2 = true := Bool.and_eq_true_iff.mpr ⟨b1_60, b1_61⟩
theorem b2_31 : checkRootTree 63488 2 = true := Bool.and_eq_true_iff.mpr ⟨b1_62, b1_63⟩
theorem b3_0 : checkRootTree 0 3 = true := Bool.and_eq_true_iff.mpr ⟨b2_0, b2_1⟩
theorem b3_1 : checkRootTree 4096 3 = true := Bool.and_eq_true_iff.mpr ⟨b2_2, b2_3⟩
theorem b3_2 : checkRootTree 8192 3 = true := Bool.and_eq_true_iff.mpr ⟨b2_4, b2_5⟩
theorem b3_3 : checkRootTree 12288 3 = true := Bool.and_eq_true_iff.mpr ⟨b2_6, b2_7⟩
theorem b3_4 : checkRootTree 16384 3 = true := Bool.and_eq_true_iff.mpr ⟨b2_8, b2_9⟩
theorem b3_5 : checkRootTree 20480 3 = true := Bool.and_eq_true_iff.mpr ⟨b2_10, b2_11⟩
theorem b3_6 : checkRootTree 24576 3 = true := Bool.and_eq_true_iff.mpr ⟨b2_12, b2_13⟩
theorem b3_7 : checkRootTree 28672 3 = true := Bool.and_eq_true_iff.mpr ⟨b2_14, b2_15⟩
theorem b3_8 : checkRootTree 32768 3 = true := Bool.and_eq_true_iff.mpr ⟨b2_16, b2_17⟩
theorem b3_9 : checkRootTree 36864 3 = true := Bool.and_eq_true_iff.mpr ⟨b2_18, b2_19⟩
theorem b3_10 : checkRootTree 40960 3 = true := Bool.and_eq_true_iff.mpr ⟨b2_20, b2_21⟩
theorem b3_11 : checkRootTree 45056 3 = true := Bool.and_eq_true_iff.mpr ⟨b2_22, b2_23⟩
theorem b3_12 : checkRootTree 49152 3 = true := Bool.and_eq_true_iff.mpr ⟨b2_24, b2_25⟩
theorem b3_13 : checkRootTree 53248 3 = true := Bool.and_eq_true_iff.mpr ⟨b2_26, b2_27⟩
theorem b3_14 : checkRootTree 57344 3 = true := Bool.and_eq_true_iff.mpr ⟨b2_28, b2_29⟩
theorem b3_15 : checkRootTree 61440 3 = true := Bool.and_eq_true_iff.mpr ⟨b2_30, b2_31⟩
theorem b4_0 : checkRootTree 0 4 = true := Bool.and_eq_true_iff.mpr ⟨b3_0, b3_1⟩
theorem b4_1 : checkRootTree 8192 4 = true := Bool.and_eq_true_iff.mpr ⟨b3_2, b3_3⟩
theorem b4_2 : checkRootTree 16384 4 = true := Bool.and_eq_true_iff.mpr ⟨b3_4, b3_5⟩
theorem b4_3 : checkRootTree 24576 4 = true := Bool.and_eq_true_iff.mpr ⟨b3_6, b3_7⟩
theorem b4_4 : checkRootTree 32768 4 = true := Bool.and_eq_true_iff.mpr ⟨b3_8, b3_9⟩
theorem b4_5 : checkRootTree 40960 4 = true := Bool.and_eq_true_iff.mpr ⟨b3_10, b3_11⟩
theorem b4_6 : checkRootTree 49152 4 = true := Bool.and_eq_true_iff.mpr ⟨b3_12, b3_13⟩
theorem b4_7 : checkRootTree 57344 4 = true := Bool.and_eq_true_iff.mpr ⟨b3_14, b3_15⟩
theorem b5_0 : checkRootTree 0 5 = true := Bool.and_eq_true_iff.mpr ⟨b4_0, b4_1⟩
theorem b5_1 : checkRootTree 16384 5 = true := Bool.and_eq_true_iff.mpr ⟨b4_2, b4_3⟩
theorem b5_2 : checkRootTree 32768 5 = true := Bool.and_eq_true_iff.mpr ⟨b4_4, b4_5⟩
theorem b5_3 : checkRootTree 49152 5 = true := Bool.and_eq_true_iff.mpr ⟨b4_6, b4_7⟩
theorem b6_0 : checkRootTree 0 6 = true := Bool.and_eq_true_iff.mpr ⟨b5_0, b5_1⟩
theorem b6_1 : checkRootTree 32768 6 = true := Bool.and_eq_true_iff.mpr ⟨b5_2, b5_3⟩
theorem b7_0 : checkRootTree 0 7 = true := Bool.and_eq_true_iff.mpr ⟨b6_0, b6_1⟩
end A394543Check


namespace A394543Check
private theorem checkRootTree_sound {lo k i : Nat} (left : lo ≤ i) (right : i < lo+512*2^k)
    (h : checkRootTree lo k = true) : checkOddRoot i = true := by
  induction k generalizing lo with
  | zero => exact block_sound left (by simpa using right) h
  | succ k ih =>
    simp only [checkRootTree,Bool.and_eq_true] at h
    rw [pow_succ] at right
    by_cases hh : i < lo + 512*2^k
    · exact ih left hh h.1
    · exact ih (le_of_not_gt hh) (by omega) h.2

theorem allRoots (i : Nat) (hi : i<62734) : checkOddRoot i = true :=
  checkRootTree_sound (Nat.zero_le i) (by omega : i < 0+512*2^7) b7_0
end A394543Check

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a394543.main) :=
  A394543Check.closing A394543Check.allRoots
