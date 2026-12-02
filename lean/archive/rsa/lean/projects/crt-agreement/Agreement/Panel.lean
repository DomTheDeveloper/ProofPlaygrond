import Agreement.DirectionCertificate

namespace Agreement.Panel
open FactoringLean.Certificate

/-- A witness at one prime power and an exclusion lattice for the next power. -/
structure PowerCert where
  base : ℕ
  exponent : ℕ
  witness : Triple
  frame : Frame
  a : ℕ
  b : ℕ
  c : ℕ

abbrev nextMod (z : PowerCert) : ℤ := (z.base:ℤ)^(z.exponent+1)
abbrev power (z : PowerCert) : ℕ := z.base^z.exponent
abbrev Valid (p q H : ℤ) (z : PowerCert) :=
  1 < z.base ∧ eligible z.witness ∧ height z.witness ≤ H ∧
  aligned p q ((z.base:ℤ)^z.exponent) z.witness ∧
  det z.frame = nextMod z ∧ validRows p q (nextMod z) (dual z.frame) ∧
  coversBox (nextMod z) (H+1) z.frame z.a z.b z.c ∧
  noShort z.frame z.a z.b z.c (H+1) = true

abbrev hasDirection (p q H : ℤ) (ell j : ℕ) :=
  ∃ v : Triple, eligible v ∧ height v ≤ H ∧ aligned p q ((ell:ℤ)^j) v

theorem exact_power {p q H : ℤ} {z : PowerCert} (hc : Valid p q H z) (j : ℕ) :
    hasDirection p q H z.base j ↔ j ≤ z.exponent := by
  obtain ⟨hbase,he,hh,ha,hdet,hv,hb,hs⟩ := hc
  have hpos : 0 < (z.base:ℤ) := by exact_mod_cast Nat.zero_lt_of_lt hbase
  constructor
  · rintro ⟨v,h₁,h₂,h₃⟩
    by_contra! hj
    have hd : nextMod z ∣ (z.base:ℤ)^j := pow_dvd_pow _ hj
    have hlow := exact_lower (pow_pos hpos _) hdet hv hb hs v h₁ (hd.trans h₃)
    omega
  · intro hj
    exact ⟨z.witness,he,hh,(pow_dvd_pow _ hj).trans ha⟩

abbrev checked (p q H : ℤ) (zs : List PowerCert) := zs.all (fun z => decide (Valid p q H z))
def capacity (zs : List PowerCert) := (zs.map power).prod

theorem checked_power {p q H : ℤ} {zs : List PowerCert} (hc : checked p q H zs = true)
    {z : PowerCert} (hz : z ∈ zs) (j : ℕ) : hasDirection p q H z.base j ↔ j ≤ z.exponent :=
  exact_power (of_decide_eq_true (List.all_eq_true.mp hc z hz)) j

/-- Different moduli may use completely different triples, chosen with full factor knowledge. -/
theorem product_bound {p q H : ℤ} (zs : List PowerCert) (f : PowerCert → ℕ)
    (hc : checked p q H zs = true) (hf : ∀ z ∈ zs, hasDirection p q H z.base (f z)) :
    (zs.map fun z => z.base^(f z)).prod ≤ capacity zs := by
  induction zs with
  | nil => simp [capacity]
  | cons z rest ih =>
    have hh : decide (Valid p q H z)=true ∧ checked p q H rest=true := by
      simpa only [checked, List.all_cons, Bool.and_eq_true] using hc
    have hz := (exact_power (of_decide_eq_true hh.1) _).mp (hf z (by simp))
    have ht := ih hh.2 (fun t ht => hf t (by simp [ht]))
    simpa [capacity] using Nat.mul_le_mul (Nat.pow_le_pow_right
      (Nat.zero_lt_of_lt (of_decide_eq_true hh.1 : Valid p q H z).1) hz) ht

theorem exchange {p q H : ℤ} {ell j : ℕ} (h : hasDirection p q H ell j) :
    hasDirection q p H ell j := by
  obtain ⟨v,hv,hh,hm⟩ := h
  refine ⟨⟨v.y,v.x,-v.z⟩,⟨hv.2.1,hv.1,hv.2.2.2.1,hv.2.2.1,?_⟩,?_,?_⟩
  · change -v.z % 4 = 0
    have e := hv.2.2.2.2
    omega
  · simpa [height, max_left_comm, max_comm, max_assoc] using hh
  · change (ell:ℤ)^j ∣ q*v.y - p*v.x - -v.z
    rw [show q*v.y-p*v.x- -v.z = -(p*v.x-q*v.y-v.z) by ring]
    exact dvd_neg.mpr hm

/-- Joint success permits one independent direction per base and per input. -/
def reachesQuarter (p q H : ℤ) (N : ℕ) (bases : List ℕ) :=
  ∃ f : ℕ → ℕ, (∀ ell ∈ bases, hasDirection p q H ell (f ell)) ∧
    N ≤ ((bases.map fun ell => ell^(f ell)).prod)^4

theorem height_mono {p q H H' : ℤ} {ell j : ℕ} (leH : H ≤ H')
    (hh : hasDirection p q H ell j) : hasDirection p q H' ell j := by
  obtain ⟨v,he,hv,ha⟩ := hh
  exact ⟨v,he,hv.trans leH,ha⟩

theorem reach_mono {p q H H' : ℤ} {N : ℕ} {bases : List ℕ} (leH : H ≤ H')
    (h : reachesQuarter p q H N bases) : reachesQuarter p q H' N bases := by
  obtain ⟨f,hf,hn⟩ := h
  exact ⟨f,fun ell he => height_mono leH (hf ell he),hn⟩

theorem below_quarter {p q H : ℤ} {N : ℕ} {zs : List PowerCert}
    (hc : checked p q H zs=true) (hn : (capacity zs)^4<N) :
    ¬reachesQuarter p q H N (zs.map PowerCert.base) := by
  rintro ⟨f,hf,hsize⟩
  have ht := product_bound zs (fun z => f z.base) hc
    (fun z hz => hf _ (List.mem_map.mpr ⟨z,hz,rfl⟩))
  simp only [List.map_map,Function.comp_def] at hsize
  have hu := Nat.pow_le_pow_left ht 4
  omega

theorem above_quarter {p q H : ℤ} {N : ℕ} {zs : List PowerCert}
    (hc : checked p q H zs=true) (hn : N≤(capacity zs)^4) (f : ℕ → ℕ)
    (fit : (zs.all fun z => decide (f z.base=z.exponent))=true) :
    reachesQuarter p q H N (zs.map PowerCert.base) := by
  have hf (z : PowerCert) (hz : z ∈ zs) : f z.base=z.exponent :=
    of_decide_eq_true (List.all_eq_true.mp fit z hz)
  refine ⟨f,?_,?_⟩
  · intro ell hell
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hell
    exact (checked_power hc hz _).mpr (hf z hz).le
  · simp only [List.map_map,Function.comp_def]
    have he : (zs.map (fun z => z.base^(f z.base)))=zs.map power :=
      List.map_congr_left (fun z hz => by rw [hf z hz])
    rw [he]
    exact hn

/-- An invertible leading coefficient and a simple linear factor at the target residue. -/
abbrev regular (p q H : ℤ) (ell : ℕ) (v : ℕ × Triple) :=
  eligible v.2 ∧ height v.2 ≤ H ∧ aligned p q ((ell:ℤ)^v.1) v.2 ∧
    ¬(ell:ℤ) ∣ v.2.x ∧ ¬(ell:ℤ) ∣ 2*v.2.x*p-v.2.z

def reachesRegular (p q H : ℤ) (N : ℕ) (bases : List ℕ) :=
  ∃ g : ℕ → ℕ × Triple, (∀ ell ∈ bases, regular p q H ell (g ell)) ∧
    N ≤ ((bases.map fun ell => ell^(g ell).1).prod)^4

theorem forget_regular {p q H : ℤ} {N : ℕ} {bases : List ℕ}
    (h : reachesRegular p q H N bases) : reachesQuarter p q H N bases := by
  obtain ⟨g,hr,hn⟩ := h
  refine ⟨fun e => (g e).1,?_,hn⟩
  intro ell hmem
  obtain ⟨ha,hb,hc,_,_⟩ := hr ell hmem
  exact ⟨(g ell).2,ha,hb,hc⟩

theorem regular_mono {p q H H' : ℤ} {N : ℕ} {bases : List ℕ}
    (leH : H ≤ H') (h : reachesRegular p q H N bases) : reachesRegular p q H' N bases := by
  obtain ⟨g,hr,hn⟩ := h
  refine ⟨g,?_,hn⟩
  intro ell hmem
  obtain ⟨ha,hb,hc,hd,he⟩ := hr ell hmem
  exact ⟨ha,hb.trans leH,hc,hd,he⟩

end Agreement.Panel
