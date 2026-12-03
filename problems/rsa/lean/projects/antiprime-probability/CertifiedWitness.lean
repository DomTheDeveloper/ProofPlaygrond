import Obstruction

/-! Kernel-checked arithmetic for the accompanying 4096-bit Pocklington witness. -/
namespace Antiprime.CertifiedWitness
set_option exponentiation.threshold 5000
set_option maxRecDepth 16384

def cutoff : ℕ := 2^1000
def A : ℕ := 33725 * 2^985 + 1
def B : ℕ := 35111 * 2^985 + 1
def C : ℕ := 33363 * 2^985 + 1
def D : ℕ := 33405 * 2^985 + 1
def p : ℕ := 24243925751642110555896870872500128775620705106181608526242662197392492897368317814630049776826719801841341539919296682216041749803909062173205818747207049851584881506961880114654868656194862001921840589418443458549769486130224245688439345210896087860038284999944679297879503980932590781391422108126421008331739044449945061096883334413156988636424830053968668273067757314372553378112465821272377864916214004213564701603933954259361493638362574387081631280545706598777828901930083573672972631882579499112453011758762526005333745969936581986264284325593868394815915835623005954270315418838470091671590410296639117852673
def q : ℕ := 24238875189148681138989580865280981951456282034018670054022117122412479312830410085510735218087171856334948237555873888873154094005653876567249191462407138791707251696260469641511566025408231449099419730687082038755393662721700612833690754533041340284305598756354228945041408074543380131742042935528909003779284282455978718315001077982806703914660126837562125726188672372117330995353868213970678977739523617292291215750584201270088902093412675836026181398906486920193819051791880043479463370612379755734434620667925495964899697787533274933749091350484863229622579232712333736763226150007743536040748902103683453419521
def rootFloor : ℕ := 24241400338863279951383462609704663012992568649270584594459318718295037132909800383061421485274163585284248125452860999142027706904561722657260299843452960991942511289188186915674700917056789828661758154192225714587987023292890027576005985249282955898283513804285852500978148533175684494825210063637740187868131707541421848487371094590282034191272565407811891836709125383880709978772414330164511797647115633187572158679093111439637577929828372070397524539440825438684190351652413328407282677266512836156985563277131907180992621184663192298879509392562933495246670857746603808620898648223378608147468537029266157950508

/-- Concrete size inequalities at both local factors and their product. -/
theorem bit_sizes :
    2^2047 ≤ q ∧ q+2 < p ∧ p < 2^2048 ∧ 2^4095 ≤ p*q ∧ p*q < 2^4096 := by decide

private theorem square_bounds :
    rootFloor^2 < p*q+1 ∧ p*q+1 < (rootFloor+1)^2 := by decide

theorem no_square (x : ℕ) : x^2 ≠ p*q+1 := by
  intro h
  by_cases hx : x≤rootFloor
  · exact (not_lt_of_ge (h ▸ Nat.pow_le_pow_left hx 2)) square_bounds.1
  · exact (not_lt_of_ge (h ▸ Nat.pow_le_pow_left (show rootFloor+1≤x by omega) 2)) square_bounds.2

theorem precheck : Twin.twinSplit (p*q) = none := by
  simp [Twin.twinSplit, no_square]

/-- For either local sign, a designated divisor exceeds the budget, divides
the selected order, and divides neither of the other factor's candidate orders. -/
structure PrivatePair (p q T a b : ℕ) : Prop where
  beyond : T<a ∧ T<b
  minus : a ∣ p-1 ∧ ¬a ∣ q-1 ∧ ¬a ∣ q+1
  plus : b ∣ p+1 ∧ ¬b ∣ q-1 ∧ ¬b ∣ q+1

theorem left_arithmetic : PrivatePair p q cutoff A B :=
  ⟨by decide,by decide,by decide⟩

theorem right_arithmetic : PrivatePair q p cutoff C D :=
  ⟨by decide,by decide,by decide⟩

private theorem selected {p q T a b m n : ℕ} (h : PrivatePair p q T a b)
    (ha : a.Prime) (hb : b.Prime) (hm : m=p-1 ∨ m=p+1) (hn : n=q-1 ∨ n=q+1) :
    ∃ r, r.Prime ∧ T<r ∧ r ∣ m ∧ ¬r ∣ n := by
  rcases hm with rfl|rfl <;> rcases hn with rfl|rfl
  · exact ⟨a,ha,h.beyond.1,h.minus.1,h.minus.2.1⟩
  · exact ⟨a,ha,h.beyond.1,h.minus.1,h.minus.2.2⟩
  · exact ⟨b,hb,h.beyond.2,h.plus.1,h.plus.2.1⟩
  · exact ⟨b,hb,h.beyond.2,h.plus.1,h.plus.2.2⟩

private theorem ceiling_eq : 2 / (cutoff:ℚ) = 1 / (2:ℚ)^999 := by
  norm_num [cutoff]

/-- The four primality premises have the corresponding Pocklington proofs
in the accompanying certificate. All remaining arithmetic is checked by Lean. -/
theorem all_signs (ha : A.Prime) (hb : B.Prime) (hc : C.Prime) (hd : D.Prime)
    (m n L e : ℕ) (hm : m=p-1 ∨ m=p+1) (hn : n=q-1 ∨ n=q+1) (hL : L≤cutoff) :
    BudgetThreshold.rate e (m/m.gcd n) (n/m.gcd n) (Budget.coveredLcm L) < 1/(2:ℚ)^999 := by
  rw [←ceiling_eq]
  apply Obstruction.rate_of_foreign_primes e (by decide) hL
  · have hp : 2 ≤ p := by decide
    omega
  · have hq : 2 ≤ q := by decide
    omega
  · exact selected left_arithmetic ha hb hm hn
  · exact selected right_arithmetic hc hd hn hm

/-- The signed local order and the public exponent in the same sign convention. -/
def localOrder (n : ℕ) (sign : ℤ) : ℕ := ((n:ℤ)-sign).natAbs
def exponent (s t : ℤ) : ℕ := ((p:ℤ)*q - s*t).natAbs

private theorem order_cases {n : ℕ} (s : ℤ) (hs : s=1 ∨ s= -1) (hn : 2≤n) :
    localOrder n s=n-1 ∨ localOrder n s=n+1 := by
  unfold localOrder
  rcases hs with rfl|rfl <;> omega

/-- For all four signs, the literal checkpoint event on a uniform pair in
finite cyclic groups with the corresponding orders has probability < 2⁻⁹⁹⁹. -/
theorem actual_all_signs (ha : A.Prime) (hb : B.Prime) (hc : C.Prime) (hd : D.Prime)
    (G H : Type*) [CommGroup G] [CommGroup H] [Finite G] [Finite H] [IsCyclic G] [IsCyclic H]
    (s t : ℤ) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1)
    (hG : Nat.card G=localOrder p s) (hH : Nat.card H=localOrder q t)
    (L : ℕ) (hL : L≤cutoff) :
    let E := exponent s t
    let steps := PublicBounds.groupedSchedule L
    1 - (Nat.card {z : G×H // ¬Chain.wins z.1 z.2 (ordCompl[2] E) (E.factorization 2) steps} : ℚ) /
      Nat.card (G×H) < 1/(2:ℚ)^999 := by
  let E := exponent s t
  let v := E.factorization 2
  let u := E/2^v
  let g := (localOrder p s).gcd (localOrder q t)
  let e := g.factorization 2
  let h := g/2^e
  have hE : E≠0 := by
    have hn : 4 ≤ (p:ℤ)*q := by decide
    dsimp [E,exponent]
    rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> omega
  have hg : g≠0 := by
    rw [show g=(Nat.card G).gcd (Nat.card H) by rw [hG,hH]]
    exact (Nat.gcd_pos_of_pos_left _ Nat.card_pos).ne'
  have hu : Odd u := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two hE)
  have hh : Odd h := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two hg)
  have hEparts : u*2^v=E := (Nat.mul_comm ..).trans (Nat.ordProj_mul_ordCompl_eq_self E 2)
  have hgparts : 2^e*h=g := Nat.ordProj_mul_ordCompl_eq_self g 2
  have ids := Antiprimes.Residual.signed_gcd p q s t hs ht
  have hm := order_cases s hs (show 2≤p by decide)
  have hn := order_cases t ht (show 2≤q by decide)
  dsimp only
  rw [←ceiling_eq]
  apply Obstruction.actual_probability_lt G H cutoff L u v e h (by decide) hL hu hh
  · rw [hG,hEparts,hgparts]
    exact ids.1
  · rw [hH,hEparts,hgparts]
    exact ids.2
  · rw [hG,hH,hgparts]
  · rw [hG,hH]
    exact selected left_arithmetic ha hb hm hn
  · rw [hG,hH]
    exact selected right_arithmetic hc hd hn hm

end Antiprime.CertifiedWitness
