import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.GCD.Basic

/-! Prime separation by residues supplied for the original integer. The executable
refinement calls gcd, powers and division. Prime lists appear in its specification.
The unconditional complete entry point verifies the prime factors of every block. -/
namespace PrimeSeparation

def yes (w : ℕ) (ps : List ℕ) := ps.filter (fun p => decide (p ∣ w))
def no (w : ℕ) (ps : List ℕ) := ps.filter (fun p => decide (¬ p ∣ w))

@[simp] theorem mem_yes {p w : ℕ} {ps : List ℕ} : p ∈ yes w ps ↔ p ∈ ps ∧ p ∣ w := by
  simp [yes]
@[simp] theorem mem_no {p w : ℕ} {ps : List ℕ} : p ∈ no w ps ↔ p ∈ ps ∧ ¬ p ∣ w := by
  simp [no]

private theorem partition_prod (ps : List ℕ) (w : ℕ) :
    ps.prod = (no w ps).prod * (yes w ps).prod := by
  induction ps with
  | nil => simp [yes, no]
  | cons p ps ih =>
    by_cases h : p ∣ w <;> simp [yes, no, h, List.prod_cons, yes, no] at ih ⊢ <;>
      rw [ih] <;> ac_rfl

private theorem prod_dvd_pow (ps : List ℕ) (w : ℕ) (h : ∀ p ∈ ps, p ∣ w) :
    ps.prod ∣ w^ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_dvd_mul (h p (by simp)) (ih (fun q hq => h q (by simp [hq])))

private theorem coprime_prod (ps : List ℕ) (w : ℕ)
    (h : ∀ p ∈ ps, Nat.Coprime p w) : Nat.Coprime ps.prod w := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    exact Nat.coprime_mul_iff_left.mpr ⟨h p (by simp), ih (fun q hq => h q (by simp [hq]))⟩

private theorem two_pow_length (ps : List ℕ) (h : ∀ p ∈ ps, Nat.Prime p) :
    2^ps.length ≤ ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h p (by simp)).two_le (ih (fun q hq => h q (by simp [hq])))

theorem saturation (ps : List ℕ) (w B : ℕ) (hB : ps.length ≤ B)
    (h : ∀ p ∈ ps, Nat.Prime p) :
    Nat.gcd ps.prod (w^B) = (yes w ps).prod := by
  rw [partition_prod ps w]
  apply Nat.gcd_mul_of_coprime_of_dvd
  · apply Nat.Coprime.pow_right
    apply coprime_prod
    intro p hp
    obtain ⟨hm, hn⟩ := mem_no.mp hp
    exact (h p hm).coprime_iff_not_dvd.mpr hn
  · apply dvd_trans (prod_dvd_pow _ _ (fun p hp => (mem_yes.mp hp).2))
    exact Nat.pow_dvd_pow _ (le_trans (List.length_filter_le ..) hB)

def refine (B : ℕ) : List ℕ → ℕ → List ℕ
  | [], x => if x = 1 then [] else [x]
  | w::ws, x => if x = 1 then [] else
      let g := Nat.gcd x (w^B)
      refine B ws g ++ refine B ws (x/g)

def bags : List ℕ → List ℕ → List (List ℕ)
  | [], ps => if ps.isEmpty then [] else [ps]
  | w::ws, ps => if ps.isEmpty then [] else bags ws (yes w ps) ++ bags ws (no w ps)

private theorem prod_one_iff_empty (ps : List ℕ) (h : ∀ p ∈ ps, Nat.Prime p) :
    ps.prod = 1 ↔ ps = [] := by
  cases ps with
  | nil => simp
  | cons p ps =>
    have bound := two_pow_length (p::ps) h
    have lower : 2 ≤ 2^(p::ps).length := by
      simp only [List.length_cons, pow_succ]
      have : 0 < 2^ps.length := Nat.two_pow_pos _
      omega
    simp only [List.cons_ne_nil, iff_false]
    omega

theorem implements_partition (B : ℕ) (ws ps : List ℕ) (hB : ps.length ≤ B)
    (h : ∀ p ∈ ps, Nat.Prime p) :
    refine B ws ps.prod = (bags ws ps).map List.prod := by
  induction ws generalizing ps with
  | nil =>
    by_cases emp : ps = []
    · subst ps; simp [refine,bags]
    · have hp := (prod_one_iff_empty ps h).not.mpr emp
      simp [refine, bags, hp, emp, List.isEmpty_iff]
  | cons w ws ih =>
    by_cases emp : ps = []
    · subst ps; simp [refine,bags]
    · have hp := (prod_one_iff_empty ps h).not.mpr emp
      have pos : 0 < (yes w ps).prod :=
        lt_of_lt_of_le (Nat.two_pow_pos _) (two_pow_length _ (fun p hm => h p (mem_yes.mp hm).1))
      have quotient : ps.prod / (yes w ps).prod = (no w ps).prod := by
        rw [partition_prod ps w, Nat.mul_div_cancel _ pos]
      simp only [refine, bags, hp, if_false, List.isEmpty_iff, emp, List.map_append]
      rw [saturation ps w B hB h, quotient, ih (yes w ps)
          (le_trans (List.length_filter_le ..) hB) (fun p hm => h p (mem_yes.mp hm).1),
        ih (no w ps) (le_trans (List.length_filter_le ..) hB)
          (fun p hm => h p (mem_no.mp hm).1)]

theorem bag_spec (ws ps zs : List ℕ) (hz : zs ∈ bags ws ps) :
    zs ≠ [] ∧ (∀ p ∈ zs, p ∈ ps) ∧
    (∀ p ∈ zs, ∀ q ∈ zs, ∀ w ∈ ws, (p ∣ w ↔ q ∣ w)) := by
  induction ws generalizing ps with
  | nil =>
    by_cases emp : ps = []
    · simp [bags,emp] at hz
    · simp [bags,List.isEmpty_iff,emp] at hz
      subst ps
      exact ⟨emp, fun _ h => h, by simp⟩
  | cons w ws ih =>
    by_cases emp : ps = []
    · simp [bags,emp] at hz
    · simp only [bags,List.isEmpty_iff,emp,if_false,List.mem_append] at hz
      rcases hz with l | r
      · obtain ⟨hn, hm, hs⟩ := ih _ l
        refine ⟨hn, fun p hp => (mem_yes.mp (hm p hp)).1, ?_⟩
        intro p hp q hq v hv
        rcases List.mem_cons.mp hv with e | tail
        · subst v; exact iff_of_true (mem_yes.mp (hm p hp)).2 (mem_yes.mp (hm q hq)).2
        · exact hs p hp q hq v tail
      · obtain ⟨hn, hm, hs⟩ := ih _ r
        refine ⟨hn, fun p hp => (mem_no.mp (hm p hp)).1, ?_⟩
        intro p hp q hq v hv
        rcases List.mem_cons.mp hv with e | tail
        · subst v; exact iff_of_false (mem_no.mp (hm p hp)).2 (mem_no.mp (hm q hq)).2
        · exact hs p hp q hq v tail

def Separates (N : ℕ) (ws : List ℕ) : Prop :=
  ∀ p q, Nat.Prime p → p ∣ N → Nat.Prime q → q ∣ N → p ≠ q →
    ∃ w ∈ ws, ¬ (p ∣ w ↔ q ∣ w)

theorem separated_prime_powers {N : ℕ} (hN : N ≠ 0) (ws : List ℕ) (sep : Separates N ws)
    {x : ℕ} (hx : x ∈ refine (N.log2+1) ws N) :
    ∃ p e : ℕ, Nat.Prime p ∧ 0 < e ∧ x = p^e := by
  let ps := N.primeFactorsList
  have prodN : ps.prod = N := Nat.prod_primeFactorsList hN
  have primes : ∀ p ∈ ps, Nat.Prime p := fun _ h => Nat.prime_of_mem_primeFactorsList h
  have length : ps.length ≤ N.log2 := (Nat.le_log2 hN).mpr (prodN ▸ two_pow_length ps primes)
  have eqn := implements_partition (N.log2+1) ws ps (by omega) primes
  rw [prodN] at eqn
  rw [eqn, List.mem_map] at hx
  obtain ⟨zs, hz, rfl⟩ := hx
  obtain ⟨nonempty, included, common⟩ := bag_spec ws ps zs hz
  cases zs with
  | nil => contradiction
  | cons p zs =>
    have pm : p ∈ p::zs := by simp
    have same : ∀ q ∈ p::zs, q = p := by
      intro q hq
      by_contra diff
      obtain ⟨w, hw, clash⟩ := sep q p (primes q (included q hq))
        (Nat.dvd_of_mem_primeFactorsList (included q hq)) (primes p (included p pm))
        (Nat.dvd_of_mem_primeFactorsList (included p pm)) diff
      exact clash (common q hq p pm w hw)
    refine ⟨p, (p::zs).length, primes p (included p pm), by simp, ?_⟩
    calc (p::zs).prod = (List.replicate (p::zs).length p).prod :=
           congrArg List.prod (List.eq_replicate_of_mem (fun q hq => same q hq))
         _ = _ := List.prod_replicate _ _

theorem refine_product (B : ℕ) (ws : List ℕ) (x : ℕ) :
    (refine B ws x).prod = x := by
  induction ws generalizing x with
  | nil => by_cases h : x = 1 <;> simp [refine,h]
  | cons w ws ih =>
    by_cases h : x = 1
    · simp [refine,h]
    · simp only [refine,h,if_false,List.prod_append,ih]
      exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

def complete (N : ℕ) (ws : List ℕ) := (refine (N.log2+1) ws N).flatMap Nat.primeFactorsList

private theorem complete_product_list (xs : List ℕ) (h : xs.prod ≠ 0) :
    (xs.flatMap Nat.primeFactorsList).prod = xs.prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.prod_cons, Nat.mul_ne_zero_iff] at h
    simp [Nat.prod_primeFactorsList h.1, ih h.2]

theorem complete_correct {N : ℕ} (hN : N ≠ 0) (ws : List ℕ) :
    (complete N ws).prod = N ∧ ∀ p ∈ complete N ws, Nat.Prime p := by
  constructor
  · unfold complete
    rw [complete_product_list _ (by rwa [refine_product]), refine_product]
  · intro p hp
    obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp hp
    exact Nat.prime_of_mem_primeFactorsList hm

/-- Exactly k binary comparisons, high bit first. -/
def rootBits (x e : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | k+1, lo =>
    if (lo+2^k)^e ≤ x then rootBits x e k (lo+2^k) else rootBits x e k lo

theorem rootBits_exact (a e k lo : ℕ) (he : 0 < e) (hl : lo ≤ a) (hu : a < lo+2^k) :
    rootBits (a^e) e k lo = a := by
  induction k generalizing lo with
  | zero => simp [rootBits] at *; omega
  | succ k ih =>
    simp only [rootBits, Nat.pow_le_pow_iff_left (by omega : e ≠ 0)]
    rw [pow_succ] at hu
    split
    · apply ih <;> omega
    · apply ih <;> omega

def rootCandidate (x e : ℕ) := rootBits x e (x.log2+1) 0

def decodeAux (x : ℕ) : ℕ → ℕ × ℕ
  | 0 => (x,1)
  | k+1 =>
    if (rootCandidate x (k+1))^(k+1) = x then (rootCandidate x (k+1),k+1) else decodeAux x k

def decode (x : ℕ) := decodeAux x (x.log2+1)

private theorem max_exponent {u e p d : ℕ} (hp : Nat.Prime p) (hd : 0 < d)
    (hle : d ≤ e) (h : u^e = p^d) : e = d ∧ u = p := by
  have he : 0 < e := by omega
  have hu : 0 < u := by
    by_contra! z
    have zero : u = 0 := by omega
    have nonzero : 0 < p^d := Nat.pow_pos hp.pos
    rw [zero, Nat.zero_pow he] at h
    omega
  have divides : p ∣ u := hp.dvd_of_dvd_pow (h ▸ dvd_pow_self p (by omega : d ≠ 0))
  have ple := Nat.le_of_dvd hu divides
  have le : p^e ≤ p^d := h ▸ Nat.pow_le_pow_left ple e
  have eq : e = d := by
    by_contra ne
    have bad := Nat.pow_lt_pow_right hp.one_lt (by omega : d < e)
    omega
  subst e
  exact ⟨rfl, le_antisymm ((Nat.pow_le_pow_iff_left (by omega : d ≠ 0)).mp h.le) ple⟩

private theorem decodeAux_prime_power (p d K : ℕ) (hp : Nat.Prime p) (hd : 0 < d)
    (hK : d ≤ K) : decodeAux (p^d) K = (p,d) := by
  induction K with
  | zero => omega
  | succ k ih =>
    unfold decodeAux
    split
    · rename_i eq
      obtain ⟨he, hu⟩ := max_exponent hp hd hK eq
      exact Prod.ext hu he
    · rename_i ne
      apply ih
      by_contra! tooLow
      have eq : k+1 = d := by omega
      subst d
      have upper : p < 0+2^((p^(k+1)).log2+1) := by
        simpa using lt_of_le_of_lt (Nat.le_pow (a := p) (by omega : 0 < k+1)) Nat.lt_log2_self
      have right := rootBits_exact p (k+1) ((p^(k+1)).log2+1) 0 (by omega) (by omega) upper
      apply ne
      simp only [rootCandidate, right]

theorem decode_prime_power (p d : ℕ) (hp : Nat.Prime p) (hd : 0 < d) :
    decode (p^d) = (p,d) := by
  have h := (Nat.le_log2 (pow_ne_zero _ hp.ne_zero)).mpr (Nat.pow_le_pow_left hp.two_le d)
  exact decodeAux_prime_power _ _ _ hp hd (by omega)

theorem decode_recovers (x k : ℕ) :
    (decodeAux x k).1 ^ (decodeAux x k).2 = x := by
  induction k with
  | zero => simp [decodeAux]
  | succ k ih =>
    unfold decodeAux
    split <;> simp_all

/-- Polynomial postprocessing for a separating input list, with no primality-test calls. -/
def fromSeparators (N : ℕ) (ws : List ℕ) := (refine (N.log2+1) ws N).map decode

theorem fromSeparators_correct {N : ℕ} (hN : N ≠ 0) (ws : List ℕ) (sep : Separates N ws) :
    ((fromSeparators N ws).map (fun z => z.1 ^ z.2)).prod = N ∧
    ∀ z ∈ fromSeparators N ws, Nat.Prime z.1 ∧ 0 < z.2 := by
  constructor
  · have identity (xs : List ℕ) :
        ((xs.map decode).map (fun z => z.1 ^ z.2)).prod = xs.prod := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons,List.prod_cons]
        rw [ih]
        exact congrArg (fun t => t * xs.prod) (decode_recovers x _)
    exact (identity _).trans (refine_product _ _ _)
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    obtain ⟨p, e, hp, he, eq⟩ := separated_prime_powers hN ws sep hx
    rw [eq,decode_prime_power p e hp he]
    exact ⟨hp,he⟩

/-- Binary modular exponentiation. Recursion follows a public bit-length bound. -/
def powLoop (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | k+1, a, e, acc =>
    if e = 0 then acc else
    powLoop n k (a*a%n) (e/2) (if e%2 = 1 then acc*a%n else acc)

def powMod (a e n : ℕ) := powLoop n (e.log2+1) (a%n) e (1%n)

def decreased (l : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, v => if v%l = 0 then (v/l) :: decreased l k (v/l) else []

def orderResidues (n : ℕ) : List ℕ := Id.run do
  let b := n.log2+1
  let small := ((List.range (b-1)).map (·+2))
  let E := small.foldl Nat.lcm 1
  let exps := E :: (small.filter (fun p => decide (Nat.Prime p))).flatMap
      (fun p => decreased p (b.log2+1) E)
  return small.flatMap (fun a => (a%n) :: exps.map (fun e => (powMod a e n+n-1)%n))

def orderCandidates (n : ℕ) := fromSeparators n (orderResidues n)

theorem orderCandidates_correct {n : ℕ} (hn : n ≠ 0) (h : Separates n (orderResidues n)) :
    ((orderCandidates n).map (fun z => z.1 ^ z.2)).prod = n ∧
    ∀ z ∈ orderCandidates n, Nat.Prime z.1 ∧ 0 < z.2 :=
  fromSeparators_correct hn _ h

#eval orderCandidates 2047
#eval orderCandidates 6887
#print axioms orderCandidates_correct

#eval fromSeparators (2^4 * 3^3 * 5^2) [2,6]
#print axioms fromSeparators_correct

#eval refine 17 [2, 6] (2^4 * 3^3 * 5^2)
#eval complete (2^4 * 3^3 * 5^2) [2,6]
#print axioms saturation
#print axioms separated_prime_powers
#print axioms complete_correct
end PrimeSeparation
