import RSA.ToothModels
import Std

/-! Exact finite counts, decimal splits and quadratic inversion in the shared
    standard-library project. Integers in [0,M) represent residue classes. -/
namespace RSA.FunctionMap

/-- The finite geometric sum of powers of 1-a. -/
private def inverseLift (a : Int) : Nat → Int
  | 0 => 0
  | k+1 => let v := inverseLift a k; v + (1 - a*v)

private theorem inverse_lift_spec (a : Int) (ha : a % 2 = 1) (k : Nat) :
    ∃ t : Int, a * inverseLift a k = 1 + 2^k*t := by
  induction k with
  | zero => exact ⟨-1, by simp [inverseLift]⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    have ha' : a = 2*(a/2)+1 := by omega
    refine ⟨-(a/2)*t, ?_⟩
    calc
      a * inverseLift a (k+1)
          = a*inverseLift a k + a*(1-a*inverseLift a k) := by
              simp [inverseLift, Int.mul_add]
      _ = 1 + 2^k*t + a*(1-(1+2^k*t)) := by rw [ht]
      _ = 1 + 2^(k+1)*(-(a/2)*t) := by
        rw [Int.pow_succ]
        have e := congrArg (fun v : Int => v * (2^k*t)) ha'
        grind

private theorem mul_reduce (a x m : Int) :
    (a*(x % m)) % m = (a*x) % m := by
  calc
    _ = (a%m * ((x%m)%m))%m := Int.mul_emod ..
    _ = _ := by rw [Int.emod_emod, ← Int.mul_emod]

private theorem undo_mul (a v m t z : Int) (h : a*v=1+m*t) :
    (a*(v*z)) % m = z % m := by
  rw [← Int.mul_assoc, h]
  have e : (1+m*t)*z = z + m*(t*z) := by grind
  rw [e, Int.add_mul_emod_self_left]

private def entry (n : Int) (k i : Nat) : Int × Int :=
  let a : Int := 2*(i : Int)+1
  (a, (inverseLift a (k+1)*n) % (2^(k+1)))

def residuePairs (n : Int) (k : Nat) : List (Int × Int) :=
  (List.range (2^k)).map (entry n k)

/-- The parameter k here is the number of bits after the first bit. -/
def IsSolution (n : Int) (k : Nat) (z : Int × Int) : Prop :=
  let m : Int := 2^(k+1)
  0 ≤ z.1 ∧ z.1 < m ∧ 0 ≤ z.2 ∧ z.2 < m ∧ z.1%2 = 1 ∧ z.2%2 = 1 ∧
    (z.1*z.2)%m = n%m

private theorem entry_exact (n : Int) (hn : n%2=1) (k i : Nat) (hi : i < 2^k) :
    IsSolution n k (entry n k i) := by
  let a : Int := 2*(i : Int)+1
  let m : Int := 2^(k+1)
  let v := inverseLift a (k+1)
  let b := (v*n)%m
  have ha : a%2=1 := by dsimp [a]; omega
  have hm : 0 < m := Int.pow_pos (by decide)
  have haBound : a < m := by
    have hc : (i : Int) < (2 : Int)^k := Int.ofNat_lt.mpr hi
    dsimp [a, m]
    rw [Int.pow_succ]
    omega
  obtain ⟨t, ht⟩ := inverse_lift_spec a ha (k+1)
  have hp : (a*b)%m = n%m := by
    change (a*((v*n)%m))%m = n%m
    rw [mul_reduce, undo_mul a v m t n ht]
  have twoDvd : (2 : Int) ∣ m := ⟨(2:Int)^k, by simp [m, Int.pow_succ, Int.mul_comm]⟩
  have parity := congrArg (fun x : Int => x%2) hp
  simp only [Int.emod_emod_of_dvd _ twoDvd] at parity
  rw [Int.mul_emod, ha, Int.one_mul, Int.emod_emod, hn] at parity
  exact ⟨by change 0 ≤ 2*(i : Int)+1; omega, haBound, Int.emod_nonneg _ (by omega : m ≠ 0),
    Int.emod_lt_of_pos _ hm, ha, parity, hp⟩

private theorem solution_mem (n : Int) (k : Nat) (z : Int × Int) (h : IsSolution n k z) :
    z ∈ residuePairs n k := by
  obtain ⟨a,b⟩ := z
  let m : Int := 2^(k+1)
  obtain ⟨ha0, haM, hb0, hbM, ha, _, hab⟩ := h
  change 0 ≤ a at ha0
  change a < m at haM
  change 0 ≤ b at hb0
  change b < m at hbM
  change a%2=1 at ha
  change (a*b)%m=n%m at hab
  let i := (a/2).toNat
  have hi : (i : Int) = a/2 := Int.toNat_of_nonneg (by omega)
  have hea : 2*(i : Int)+1 = a := by omega
  have ilk : i < 2^k := by
    apply Int.ofNat_lt.mp
    change (i : Int) < (2:Int)^k
    dsimp [m] at haM
    rw [Int.pow_succ] at haM
    omega
  let v := inverseLift a (k+1)
  obtain ⟨t,ht⟩ := inverse_lift_spec a ha (k+1)
  have hv : v*a = 1+m*t := by rw [Int.mul_comm]; exact ht
  have he : (v*n)%m = b := by
    calc
      (v*n)%m = (v*(n%m))%m := (mul_reduce ..).symm
      _ = (v*((a*b)%m))%m := by rw [hab]
      _ = (v*(a*b))%m := mul_reduce ..
      _ = b%m := undo_mul v a m t b hv
      _ = b := Int.emod_eq_of_lt hb0 hbM
  apply List.mem_map.mpr
  exact ⟨i, List.mem_range.mpr ilk, by simpa [entry, hea, v, m] using he⟩

/-- Exactly 2^k distinct ordered solutions modulo 2^(k+1), with no missing
    residues. This covers every positive bit width, including width one. -/
theorem bitLifting (n : Int) (hn : n%2=1) (k : Nat) :
    (residuePairs n k).length = 2^k ∧ (residuePairs n k).Nodup ∧
    ∀ z, z ∈ residuePairs n k ↔ IsSolution n k z := by
  refine ⟨by simp [residuePairs], ?_, ?_⟩
  · apply List.Pairwise.map (entry n k) _ List.nodup_range
    intro i j hij he
    have h := congrArg Prod.fst he
    change 2*(i:Int)+1 = 2*(j:Int)+1 at h
    omega
  · intro z
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      exact entry_exact n hn k i (List.mem_range.mp hi)
    · exact solution_mem n k z

/-- Trial divisors 2,...,n-1 give an executable primality predicate. -/
def prime (n : Nat) : Bool :=
  decide (2 ≤ n) && (List.range (n-2)).all (fun j => n % (j+2) != 0)

theorem prime_iff (n : Nat) :
    prime n = true ↔ 2 ≤ n ∧ ∀ d, 2 ≤ d → d < n → n % d ≠ 0 := by
  simp only [prime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, bne_iff_ne]
  constructor
  · rintro ⟨hn,h⟩
    refine ⟨hn, ?_⟩
    intro d hd hdn
    have he : d-2+2 = d := by omega
    simpa [he] using h (d-2) (by omega)
  · rintro ⟨hn,h⟩
    exact ⟨hn, fun i hi => h (i+2) (by omega) (by omega)⟩

def split (c k : Nat) : Nat × Nat := (c / 10^k, c % 10^k)

def validCut (c k : Nat) : Bool :=
  let (p,q) := split c k
  decide (10^(k-1) ≤ q) && prime p && prime q

def primeCuts (c d : Nat) : List Nat :=
  ((List.range (d-1)).map (·+1)).filter (validCut c)

theorem cut_iff (c d k : Nat) :
    k ∈ primeCuts c d ↔ 0 < k ∧ k < d ∧ validCut c k = true := by
  simp only [primeCuts, List.mem_filter, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,h⟩
    exact ⟨by omega, by omega, h⟩
  · rintro ⟨hk,hd,h⟩
    exact ⟨⟨k-1, by omega, by omega⟩,h⟩

/-- A genuine concatenation of two primes occurs in the cut list. The
    strict upper bound on c supplies the total width, and the two bounds
    on q make its suffix exactly k digits with no leading zero. -/
theorem genuineSplitMem {c d p q k : Nat} (hw : c < 10^d)
    (hk : 0 < k) (hl : 10^(k-1) ≤ q) (hu : q < 10^k)
    (hc : c = p*10^k+q) (hp : prime p = true) (hq : prime q = true) :
    (p,q) ∈ (primeCuts c d).map (split c) := by
  have hpp := ((prime_iff p).mp hp).1
  have hpos : 0 < 10^k := Nat.pow_pos (by decide)
  have hklt : k < d := by
    by_cases h : k < d
    · exact h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : d ≤ k)
    have hmul := Nat.mul_le_mul_right (10^k) (by omega : 1 ≤ p)
    simp only [Nat.one_mul] at hmul
    omega
  have hsplit : split c k = (p,q) := by
    simp [split, hc, Nat.add_comm (p*10^k) q, Nat.add_mul_div_right _ _ hpos,
      Nat.div_eq_of_lt hu, Nat.mod_eq_of_lt hu]
  have hcut : validCut c k = true := by simp [validCut, hsplit, hl, hp, hq]
  exact List.mem_map.mpr ⟨k, (cut_iff c d k).mpr ⟨hk,hklt,hcut⟩, hsplit⟩

/-- One ordered candidate per internal decimal boundary of a d-digit word. -/
theorem concatenationBound (c d : Nat) :
    ((primeCuts c d).map (split c)).length ≤ d-1 := by
  simpa [primeCuts] using
    List.length_filter_le (validCut c) ((List.range (d-1)).map (·+1))

theorem quadraticRoots (p q x : Int) :
    x^2-(p+q)*x+p*q = 0 ↔ x=p ∨ x=q := by
  have eqn : x^2-(p+q)*x+p*q = (x-p)*(x-q) := by grind
  rw [eqn, Int.mul_eq_zero]
  omega

theorem orderedInverse (p q r t : Int) (hp : q<p) (hr : t<r)
    (hs : r+t=p+q) (hn : r*t=p*q) : r=p ∧ t=q := by
  have h₁ : r^2-(p+q)*r+p*q = 0 := by rw [← hs, ← hn]; grind
  have h₂ : t^2-(p+q)*t+p*q = 0 := by rw [← hs, ← hn]; grind
  have := (quadraticRoots p q r).mp h₁
  have := (quadraticRoots p q t).mp h₂
  omega

def fromSumProduct (s n : Nat) : Nat × Nat :=
  let d := (s^2-4*n).sqrt
  ((s+d)/2, (s-d)/2)

theorem quadraticInverse (p q : Nat) (h : q ≤ p) :
    fromSumProduct (p+q) (p*q) = (p,q) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  have hs : (q+d+q)^2 = 4*((q+d)*q)+d*d := by grind
  have hd : (q+d+q)^2 - 4*((q+d)*q) = d*d := by omega
  have hr : (d*d).sqrt = d := RSA.ToothModels.sqrt_witness (by omega) (by grind)
  simp only [fromSumProduct, hd, hr, Prod.mk.injEq]
  omega

/-- The square-packing template used in each round of the generator. -/
theorem squarePacking (a b p q : Nat) (ha : 0 < a) (hb : 0 < b)
    (hc : b ≤ 2*a) (h : q < p) :
    let z := a*p^2+b*q
    (z/a).sqrt = p ∧ (z-a*p^2)/b = q := by
  dsimp
  have hlow : a*(p*p) ≤ a*p^2+b*q := by simp [Nat.pow_succ]
  have h₁ := Nat.mul_le_mul_right q hc
  have h₂ := Nat.mul_lt_mul_of_pos_left h (by omega : 0 < 2*a)
  have hhi : a*p^2+b*q < (p+1)*(p+1)*a := by grind
  constructor
  · apply RSA.ToothModels.sqrt_witness
    · apply (Nat.le_div_iff_mul_le ha).mpr
      simpa [Nat.mul_comm] using hlow
    · exact (Nat.div_lt_iff_lt_mul ha).mpr hhi
  · simp [Nat.mul_comm b q, hb]

def inStudy (p q : Nat) : Bool :=
  prime p && prime q && decide (5 ≤ q ∧ q < p ∧ p ≤ 2*q ∧ p < 2000)

def phi (p q : Nat) := (p-1)*(q-1)
def sigma (p q : Nat) := (p+1)*(q+1)
def squares (p q : Nat) := p^2+q^2

theorem phiCollision : inStudy 61 43 ∧ inStudy 71 37 ∧
    phi 61 43 = 2520 ∧ phi 71 37 = 2520 := by decide
theorem sigmaCollision : inStudy 71 59 ∧ inStudy 79 53 ∧
    sigma 71 59 = 4320 ∧ sigma 79 53 = 4320 := by decide
theorem squaresCollision : inStudy 37 29 ∧ inStudy 41 23 ∧
    squares 37 29 = 2210 ∧ squares 41 23 = 2210 := by decide

/-- Sparse integer polynomial. A term represents coefficient * X^i * Y^j. -/
structure Monomial where
  coefficient : Int
  i : Nat
  j : Nat

def evaluate (terms : List Monomial) (x y : Int) : Int :=
  (terms.map (fun t => t.coefficient * x^t.i * y^t.j)).sum

/-- Substitute Y = N/X and multiply through by X^d, where every j ≤ d. -/
def specialize (terms : List Monomial) (d : Nat) (n x : Int) : Int :=
  (terms.map (fun t => t.coefficient * x^t.i * n^t.j * x^(d-t.j))).sum

theorem specializeAtProduct (terms : List Monomial) (d : Nat) (p q : Int)
    (hd : ∀ t ∈ terms, t.j ≤ d) :
    specialize terms d (p*q) p = p^d * evaluate terms p q := by
  induction terms with
  | nil => simp [evaluate, specialize]
  | cons t ts ih =>
    have hj := hd t (by simp)
    have htail := ih (fun u hu => hd u (by simp [hu]))
    have hp : p^t.j * p^(d-t.j) = p^d := by
      rw [← Int.pow_add, Nat.add_sub_of_le hj]
    change t.coefficient * p^t.i * (p*q)^t.j * p^(d-t.j) + specialize ts d (p*q) p =
      p^d * (t.coefficient * p^t.i * q^t.j + evaluate ts p q)
    rw [htail, Int.mul_pow, Int.mul_add]
    congr 1
    rw [← hp]
    ac_rfl

theorem observationHasRoot (terms : List Monomial) (d : Nat) (p q v : Int)
    (hd : ∀ t ∈ terms, t.j ≤ d) (hv : v = evaluate terms p q) :
    specialize terms d (p*q) p - v * p^d = 0 := by
  rw [specializeAtProduct terms d p q hd, hv, Int.mul_comm]
  omega

/-- Two identities for the weighted quadratic on a fixed product. -/
theorem weightedNormIdentities (a b p q : Int) :
    let t := a*p^2 + b*q^2
    let n := p*q
    t^2 - 4*a*b*n^2 = (a*p^2-b*q^2)^2 ∧ a*p^4 - t*p^2 + b*n^2 = 0 := by
  dsimp
  constructor <;> grind

end RSA.FunctionMap
