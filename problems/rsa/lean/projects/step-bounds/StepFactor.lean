import CubeRootFactor

/-!
A signed-binary offset search with one charged call for each candidate slot.
Integer arithmetic inside a call is costed separately in the mathematical report.
-/
namespace StepFactor

/-- Successful responses must be proper smaller divisors. -/
def isHit (n a : Nat) (offset : Int) : Bool :=
  let d := ((a : Int) - offset).toNat
  decide (2 ≤ d ∧ d ≤ a ∧ d < n ∧ n % d = 0)

/-- Nonadjacent signed words with m positions and exactly h nonzero digits.
The leftmost nonzero digit is followed by a zero. Order: +, -, zero. -/
def layer : Nat → Nat → List Int
  | _, 0 => [0]
  | 0, _+1 => []
  | 1, h+1 => if h = 0 then [1,-1] else []
  | m+2, h+1 =>
    let p : Int := 2^(m+1)
    ((layer m h).map (fun v => p+v)) ++
      ((layer m h).map (fun v => -p+v)) ++ layer (m+1) (h+1)

/-- Number of k-subsets of an n-set. This multiplicative recurrence costs O(k)
arithmetic steps even on the large audit examples. -/
def chooseFast (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => chooseFast n k * (n-k) / (k+1)

def closedCount (m h : Nat) :=
  if h ≤ (m+1)/2 then 2^h * chooseFast (m-h+1) h else 0

def layerNumber : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | 1, h+1 => if h = 0 then 2 else 0
  | m+2, h+1 => 2*layerNumber m h + layerNumber (m+1) (h+1)

theorem layer_length (m h : Nat) : (layer m h).length = layerNumber m h := by
  induction m using Nat.strongRecOn generalizing h with
  | ind m ih =>
    rcases m with _|m
    · cases h <;> simp [layer,layerNumber]
    rcases m with _|m
    · cases h with
      | zero => rfl
      | succ h => by_cases eq : h = 0 <;> simp [layer,layerNumber,eq]
    cases h with
    | zero => rfl
    | succ h =>
      simp only [layer,layerNumber,List.length_append,List.length_map]
      rw [ih m (by omega), ih (m+1) (by omega)]
      omega

/-- Count executed candidate queries up to and including the first success. -/
def scan (f : Int → Bool) : List Int → Option Int × Nat
  | [] => (none,0)
  | x::xs => if f x then (some x,1) else
    let r := scan f xs
    (r.1,r.2+1)

/-- Exact minimal prefix in the specified order, including the successful query. -/
theorem scan_first (f : Int → Bool) (before after : List Int) (hit : Int)
    (reject : ∀ v ∈ before, f v = false) (accept : f hit = true) :
    scan f (before ++ hit :: after) = (some hit,before.length+1) := by
  induction before with
  | nil => simp [scan,accept]
  | cons x xs ih =>
    have hx := reject x (by simp)
    have ht : ∀ v ∈ xs, f v = false := fun v hv => reject v (by simp [hv])
    simp [scan,hx,ih ht,Nat.add_assoc]

theorem scan_none (f : Int → Bool) (xs : List Int)
    (h : ∀ v ∈ xs, f v = false) : scan f xs = (none,xs.length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ v ∈ xs, f v = false := fun v hv => h v (by simp [hv])
    simp [scan,hx,ih ht]

theorem scan_bound (f : Int → Bool) (xs : List Int) : (scan f xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [scan]
  | cons x xs ih =>
    cases hx : f x <;> simp [scan,hx] <;> omega

theorem scan_found {f : Int → Bool} {xs : List Int} {x : Int}
    (h : (scan f xs).1 = some x) : f x = true := by
  induction xs with
  | nil => simp [scan] at h
  | cons a xs ih =>
    cases ha : f a with
    | false =>
      simp [scan,ha] at h
      exact ih h
    | true =>
      simp [scan,ha] at h
      simpa [← h] using ha

theorem scan_covers (f : Int → Bool) (xs : List Int) (x : Int)
    (mem : x ∈ xs) (yes : f x = true) : (scan f xs).1 ≠ none := by
  induction xs with
  | nil => simp at mem
  | cons a xs ih =>
    cases ha : f a with
    | true => simp [scan,ha]
    | false =>
      simp [scan,ha]
      apply ih
      rcases List.mem_cons.mp mem with e|e
      · subst x
        simp [ha] at yes
      · exact e

/-- Concatenation by nonzero-digit budget, using canonical nonadjacent words. -/
def stream (m k : Nat) := ((List.range (k+1)).flatMap (layer m))

def width (n : Nat) := (CubeRootFactor.floorRoot n).log2 + 2

structure Answer where
  divisor : Option Nat
  probes : Nat
  deriving Repr, DecidableEq

def split (n cap : Nat) : Answer :=
  let a := (CubeRootFactor.floorRoot n)
  let m := width n
  let work := scan (isHit n a) (stream m (min cap ((m+1)/2)))
  ⟨work.1.map (fun off => ((a : Int)-off).toNat),work.2⟩

theorem split_sound {n cap d : Nat} (h : (split n cap).divisor = some d) :
    2 ≤ d ∧ d ≤ (CubeRootFactor.floorRoot n) ∧ d < n ∧ d ∣ n := by
  simp only [split] at h
  cases hoff : (scan (isHit n (CubeRootFactor.floorRoot n))
      (stream (width n) (min cap ((width n+1)/2)))).1 with
  | none => simp [hoff] at h
  | some off =>
    simp [hoff] at h
    subst d
    have hh := scan_found hoff
    simp only [isHit,decide_eq_true_eq] at hh
    exact ⟨hh.1,hh.2.1,hh.2.2.1,Nat.dvd_of_mod_eq_zero hh.2.2.2⟩

theorem split_queries (n cap : Nat) :
    (split n cap).probes ≤ (stream (width n) (min cap ((width n+1)/2))).length :=
  scan_bound _ _

theorem split_covers {n cap : Nat} {off : Int}
    (inPool : off ∈ stream (width n) (min cap ((width n+1)/2)))
    (yes : isHit n (CubeRootFactor.floorRoot n) off = true) : (split n cap).divisor ≠ none := by
  have h := scan_covers _ _ _ inPool yes
  simpa [split] using h

private theorem productAppend (xs ys : List Nat) :
    CubeRootFactor.product (xs ++ ys) = CubeRootFactor.product xs * CubeRootFactor.product ys := by
  induction xs with
  | nil => simp [CubeRootFactor.product]
  | cons a as ih => simp [CubeRootFactor.product, ih, Nat.mul_assoc]

/-- Exact fallback from the previous certified cube-root search. -/
def factor (n cap : Nat) : List Nat :=
  match (split n cap).divisor with
  | none => (CubeRootFactor.run n).factors
  | some d => (CubeRootFactor.run d).factors ++ (CubeRootFactor.run (n/d)).factors

theorem factor_correct (n cap : Nat) (hn : 2 ≤ n) :
    CubeRootFactor.product (factor n cap) = n ∧ ∀ p ∈ factor n cap, CubeRootFactor.Prime p := by
  unfold factor
  cases h : (split n cap).divisor with
  | none =>
    have t := CubeRootFactor.run_spec n hn
    exact ⟨t.1,t.2.1⟩
  | some d =>
    obtain ⟨hd,_,hlt,div⟩ := split_sound h
    have eq := Nat.mul_div_cancel' div
    have hq : 2 ≤ n / d := by
      apply Nat.le_of_not_gt
      intro small
      have low : n/d ≤ 1 := by omega
      have lim := Nat.mul_le_mul_left d low
      simp only [Nat.mul_one,eq] at lim
      omega
    have td := CubeRootFactor.run_spec d hd
    have tq := CubeRootFactor.run_spec (n/d) hq
    constructor
    · rw [productAppend,td.1,tq.1,eq]
    · intro p hp
      rcases List.mem_append.mp hp with h|h
      · exact td.2.1 _ h
      · exact tq.2.1 _ h

/-- A course-of-values induction bounds the exact combinatorial layer count. -/
theorem layer_polynomial (m h : Nat) : layerNumber m h ≤ (2*(m+1))^h := by
  induction m using Nat.strongRecOn generalizing h with
  | ind m ih =>
    rcases m with _|m
    · cases h <;> simp [layerNumber]
    rcases m with _|m
    · cases h with
      | zero => simp [layerNumber]
      | succ h =>
        cases h with
        | zero => decide
        | succ h => simp [layerNumber]
    cases h with
    | zero => simp [layerNumber]
    | succ h =>
      let b := 2*(m+2)
      have small : layerNumber m h ≤ b^h :=
        Nat.le_trans (ih m (by omega) h) (Nat.pow_le_pow_left (by dsimp [b]; omega) h)
      have prev : layerNumber (m+1) (h+1) ≤ b^(h+1) := by
        simpa [b,Nat.add_assoc] using ih (m+1) (by omega) (h+1)
      have raised : b^h ≤ (b+2)^h := Nat.pow_le_pow_left (by omega) h
      have target : b^(h+1) + 2*b^h ≤ (b+2)^(h+1) := by
        simp only [Nat.pow_succ]
        calc
          b^h*b + 2*b^h = b^h*(b+2) := by rw [Nat.mul_add, Nat.mul_comm (b^h) 2]
          _ ≤ (b+2)^h*(b+2) := Nat.mul_le_mul_right _ raised
      have sumle := Nat.add_le_add (Nat.mul_le_mul_left 2 small) prev
      have same : 2*(m+2+1) = b+2 := by dsimp [b]; omega
      rw [layerNumber,same]
      exact Nat.le_trans sumle (by simpa [Nat.add_comm] using target)

theorem stream_polynomial (m k : Nat) : (stream m k).length ≤ (k+1)*(2*(m+1))^k := by
  induction k with
  | zero =>
    have r : List.range 1 = [0] := by decide
    simp [stream,r,layer]
  | succ k ih =>
    have app : stream m (k+1) = stream m k ++ layer m (k+1) := by
      simp [stream,List.range_succ,List.flatMap_append]
    have grow : (2*(m+1))^k ≤ (2*(m+1))^(k+1) := by
      rw [Nat.pow_succ]
      have := Nat.mul_le_mul_left ((2*(m+1))^k) (show 1 ≤ 2*(m+1) by omega)
      simpa using this
    have right := layer_polynomial m (k+1)
    have left := Nat.le_trans ih (Nat.mul_le_mul_left (k+1) grow)
    rw [app,List.length_append,layer_length,Nat.succ_mul]
    exact Nat.add_le_add left right

/-- The binary-input split makes polynomially many candidate queries for each fixed cap. -/
theorem capped_queries (n k : Nat) : (split n k).probes ≤ (k+1)*(2*(width n+1))^k := by
  let h := min k ((width n+1)/2)
  have hh : h ≤ k := Nat.min_le_left _ _
  have base : 0 < 2*(width n+1) := by omega
  have up : (2*(width n+1))^h ≤ (2*(width n+1))^k :=
    Nat.pow_le_pow_right base hh
  exact Nat.le_trans (split_queries n k) (Nat.le_trans (stream_polynomial (width n) h)
    (Nat.mul_le_mul (by omega : h+1 ≤ k+1) up))

/-- A product query over a list of positive candidates strictly below the modulus. -/
def checked (n d : Nat) : Option Nat :=
  if 1 < d ∧ d < n ∧ d ∣ n then some d else none

private theorem checked_sound {n d g : Nat} (hit : checked n d = some g) :
    1 < g ∧ g < n ∧ g ∣ n := by
  unfold checked at hit
  split at hit
  next h => simp at hit; subst g; exact h
  next => contradiction

def findGcd (n : Nat) : List Nat → Option Nat
  | [] => none
  | x::xs => match checked n (Nat.gcd n x) with
    | some g => some g
    | none => findGcd n xs

private theorem findGcd_sound (n : Nat) (xs : List Nat) (g : Nat)
    (hit : findGcd n xs = some g) : 1 < g ∧ g < n ∧ g ∣ n := by
  induction xs with
  | nil => simp [findGcd] at hit
  | cons x xs ih =>
    cases hc : checked n (Nat.gcd n x) with
    | none => simpa [findGcd,hc] using ih (by simpa [findGcd,hc] using hit)
    | some d =>
      simp [findGcd,hc] at hit
      subst d
      exact checked_sound hc

private theorem findGcd_hit {n x : Nat} {xs : List Nat}
    (mem : x ∈ xs) (valid : 1 ≤ x ∧ x < n)
    (nonunit : 1 < Nat.gcd n x) : findGcd n xs ≠ none := by
  induction xs with
  | nil => simp at mem
  | cons y ys ih =>
    cases h : checked n (Nat.gcd n y) with
    | some d => simp [findGcd,h]
    | none =>
      rw [findGcd,h]
      rcases List.mem_cons.mp mem with eq | rest
      · subst y
        have bound : Nat.gcd n x ≤ x := Nat.le_of_dvd valid.1 (Nat.gcd_dvd_right _ _)
        have prop : 1 < Nat.gcd n x ∧ Nat.gcd n x < n ∧ Nat.gcd n x ∣ n :=
          ⟨nonunit,by omega,Nat.gcd_dvd_left _ _⟩
        simp [checked,prop] at h
      · exact ih rest

def bucket (n : Nat) (xs : List Nat) : Option Nat :=
  let g := Nat.gcd n (CubeRootFactor.product xs)
  if g = n then findGcd n xs else checked n g

theorem bucket_sound {n : Nat} {xs : List Nat} {g : Nat}
    (hit : bucket n xs = some g) : 1 < g ∧ g < n ∧ g ∣ n := by
  simp only [bucket] at hit
  split at hit
  next => exact findGcd_sound _ _ _ hit
  next => exact checked_sound hit

private theorem divides_product {d v : Nat} {xs : List Nat} (mem : v ∈ xs) (dvd : d ∣ v) :
    d ∣ CubeRootFactor.product xs := by
  induction xs with
  | nil => simp at mem
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with eq|rest
    · subst a; exact Nat.dvd_mul_right_of_dvd dvd _
    · exact Nat.dvd_mul_left_of_dvd (ih rest) _

theorem bucket_covers {n v d : Nat} {xs : List Nat} (mem : v ∈ xs)
    (range : 1 ≤ v ∧ v < n) (big : 1 < d) (dn : d ∣ n) (dv : d ∣ v) :
    bucket n xs ≠ none := by
  have positive : 0 < n := by omega
  have gv := Nat.dvd_gcd dn dv
  have gpos : 0 < Nat.gcd n v := Nat.gcd_pos_of_pos_left _ positive
  have small := Nat.le_of_dvd gpos gv
  simp only [bucket]
  split
  next => exact findGcd_hit mem range (by omega)
  next diff =>
    let g := Nat.gcd n (CubeRootFactor.product xs)
    have dp := Nat.dvd_gcd dn (divides_product mem dv)
    have gp : 0 < g := Nat.gcd_pos_of_pos_left _ positive
    have lower : d ≤ g := Nat.le_of_dvd gp dp
    have gn : g ∣ n := Nat.gcd_dvd_left _ _
    have upper := Nat.le_of_dvd positive gn
    have ne : g ≠ n := diff
    have hp : 1 < g ∧ g < n ∧ g ∣ n := ⟨by omega,by omega,gn⟩
    change checked n g ≠ none
    simp [checked,hp]

/-- A transparent specification of the meet-in-the-middle computation. Python
evaluates these products via remainder trees and shares work across buckets. -/
def withBucket (n a : Nat) (low : List Int) (v : Int) : Option Nat :=
  let xs := (low.map (fun u => ((a:Int)-u-v).toNat)).filter (fun d => 1 ≤ d && d < n)
  bucket n xs

def pairSplit (n h : Nat) : Option Nat :=
  let a := CubeRootFactor.floorRoot n
  let m := width n
  let low := layer m (h/2)
  let high := layer m (h-h/2)
  high.findSome? (withBucket n a low)


/-- Canonical signed digits, least significant first. -/
def nafDigits : Nat → List Int
  | 0 => []
  | n+1 =>
    let t := (n+1)/2
    if (n+1)%2 = 0 then 0 :: nafDigits t
    else if (n+1)%4 = 1 then 1 :: nafDigits t
    else (-1) :: nafDigits (t+1)
termination_by n => n
decreasing_by all_goals omega

def value : List Int → Int
  | [] => 0
  | d::ds => d + 2*value ds

theorem naf_value (n : Nat) : value (nafDigits n) = (n:Int) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _|k
    · rw [nafDigits,value]; rfl
    rw [nafDigits]
    split
    next even =>
      simp only [value,ih ((k+1)/2) (by omega)]
      omega
    next odd =>
      split
      next one =>
        simp only [value,ih ((k+1)/2) (by omega)]
        omega
      next three =>
        simp only [value,ih ((k+1)/2+1) (by omega)]
        omega

def weight (ds : List Int) : Nat := (ds.filter (fun d => d != 0)).length

/-- One-based rank inside an exact-weight layer. Digits are high first and padded. -/
def within : Nat → Nat → List Int → Nat
  | _,0,_ => 1
  | 0,_,_ => 1
  | _+1,_+1,[] => 1
  | m+1,h+1,d::rest =>
    let count := closedCount (m-1) h
    if d = 0 then 2*count + within m (h+1) rest
    else (if d < 0 then count else 0) + within (m-1) h rest.tail

def digitsFuel : Nat → Nat → List Int
  | 0,_ => []
  | _+1,0 => []
  | f+1,n+1 =>
    let t := (n+1)/2
    if (n+1)%2 = 0 then 0 :: digitsFuel f t
    else if (n+1)%4 = 1 then 1 :: digitsFuel f t
    else (-1) :: digitsFuel f (t+1)

theorem digitsFuel_eq (fuel n : Nat) (enough : n ≤ fuel) : digitsFuel fuel n = nafDigits n := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := by omega
    subst n; rw [digitsFuel,nafDigits]
  | succ fuel ih =>
    cases n with
    | zero => rw [digitsFuel,nafDigits]
    | succ n =>
      rw [digitsFuel,nafDigits]
      split
      next h => rw [ih _ (by omega)]
      next h =>
        split
        next h2 => rw [ih _ (by omega)]
        next h2 => rw [ih _ (by omega)]


def rankOf (m off : Nat) : Nat :=
  let ds := digitsFuel off off
  let w := weight ds
  let word := List.replicate (m-ds.length) (0:Int) ++ ds.reverse
  ((List.range w).map (closedCount m)).sum + within m w word

/-- Count the selected candidate queries in every possible prefix of the fixed stream.
Extra values in A after the first hit cannot change its rank. -/
theorem reached_at (n a : Nat) (A B : List Int) (x : Int)
    (prior : ∀ y ∈ A, isHit n a y = false) (yes : isHit n a x = true) :
    (scan (isHit n a) (A ++ x::B)).2 = A.length+1 := by
  rw [scan_first _ _ _ _ prior yes]


#print axioms naf_value
#check capped_queries
#print axioms factor_correct
#print axioms scan_first
#print axioms capped_queries
#print axioms bucket_covers


/-- Candidate number zero in the wheel order is the first residue passing the filter. -/
def ceilRoot (n : Nat) := let a := CubeRootFactor.floorRoot n; if a*a=n then a else a+1

def residues (n : Nat) : List Nat :=
  (List.range 16).filter fun j =>
    let t := ceilRoot n+j
    [0,1,4,9].contains ((t*t-n)%16)

def fermatAt (n t : Nat) : Option Nat :=
  let r := t*t-n
  let v := CubeRootFactor.floorRoot r
  if v*v = r then checked n (t-v) else none

def wheelSplit (n radius : Nat) : Option Nat × Nat :=
  let points := ((List.range (radius/16+1)).flatMap fun b =>
    (residues n).map (fun j => 16*b+j)).filter (fun z => z ≤ radius)
  let off := scan (fun z => (fermatAt n (ceilRoot n+z.toNat)).isSome)
    (points.map (fun z : Nat => (z : Int)))
  (off.1.bind (fun z => fermatAt n (ceilRoot n+z.toNat)),off.2)

theorem square_mod_sixteen (v : Nat) : (v*v)%16 ∈ [0,1,4,9] := by
  have table : ∀ x : Fin 16, (x.val*x.val)%16 ∈ [0,1,4,9] := by decide
  have h := table ⟨v%16,Nat.mod_lt _ (by decide)⟩
  have e : (v%16*(v%16))%16 = (v*v)%16 := (Nat.mul_mod v v 16).symm
  exact e ▸ h

theorem fermatAt_sound {n t g : Nat} (hit : fermatAt n t = some g) :
    1 < g ∧ g < n ∧ g ∣ n := by
  simp only [fermatAt] at hit
  split at hit
  next => exact checked_sound hit
  next => contradiction

theorem wheel_sound {n radius g : Nat} (hit : (wheelSplit n radius).1 = some g) :
    1 < g ∧ g < n ∧ g ∣ n := by
  simp only [wheelSplit] at hit
  cases pick : (scan (fun z : Int => (fermatAt n (ceilRoot n+z.toNat)).isSome)
    (((List.range (radius/16+1)).flatMap (fun b =>
      (residues n).map (fun j => 16*b+j))).filter
        (fun z => decide (z ≤ radius)) |>.map (fun z : Nat => (z : Int)))).1 with
  | none => simp [pick] at hit
  | some z =>
    simp [pick] at hit
    exact fermatAt_sound hit

theorem prime_square_one (p : Nat) (hp : 2 ≤ p) :
    split (p*p) 0 = ⟨some p,1⟩ := by
  have sq : CubeRootFactor.floorRoot (p*p) = p := CubeRootFactor.floorRoot_square p
  have lt : p < p*p := by
    have h := Nat.mul_le_mul_left p hp
    omega
  have dvd : (p*p)%p = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right _ _)
  have r : List.range 1 = [0] := by decide
  simp [split,stream,r,layer,scan,isHit,sq,hp,lt,dvd]

#print axioms wheel_sound
#print axioms prime_square_one
private theorem findSome_sound {f : Int → Option Nat} (n : Nat) (xs : List Int)
    (safe : ∀ v g, f v = some g → 1 < g ∧ g < n ∧ g ∣ n) (g : Nat)
    (found : xs.findSome? f = some g) : 1 < g ∧ g < n ∧ g ∣ n := by
  induction xs with
  | nil => simp [List.findSome?] at found
  | cons a xs ih =>
    cases h : f a with
    | none => exact ih (by simpa [List.findSome?,h] using found)
    | some d =>
      simp [List.findSome?,h] at found
      subst d
      exact safe _ _ h

theorem pairSplit_sound {n h g : Nat} (found : pairSplit n h = some g) :
    1 < g ∧ g < n ∧ g ∣ n := by
  unfold pairSplit at found
  apply findSome_sound _ _ _ _ found
  intro v d h
  exact bucket_sound h

-- The examples also cross-check the signed ordering.
#print axioms pairSplit_sound
/-- Count nonadjacent supports with h occupied positions, ignoring their signs. -/
def supportCount : Nat → Nat → Nat
  | _,0 => 1
  | 0,_+1 => 0
  | 1,h+1 => if h=0 then 1 else 0
  | m+2,h+1 => supportCount m h + supportCount (m+1) (h+1)

theorem layer_signed_count (m h : Nat) : layerNumber m h = 2^h * supportCount m h := by
  induction m using Nat.strongRecOn generalizing h with
  | ind m ih =>
    rcases m with _|m
    · cases h <;> simp [layerNumber,supportCount]
    rcases m with _|m
    · cases h with
      | zero => rfl
      | succ h => by_cases e : h=0 <;> simp [layerNumber,supportCount,e]
    cases h with
    | zero => simp [layerNumber,supportCount]
    | succ h =>
      rw [layerNumber,supportCount,ih m (by omega),ih (m+1) (by omega),Nat.mul_add,Nat.pow_succ]
      congr 1
      ac_rfl

theorem support_positive (m h : Nat) (room : 2*h ≤ m+1) : 0 < supportCount m h := by
  induction m using Nat.strongRecOn generalizing h with
  | ind m ih =>
    rcases m with _|m
    · have : h=0 := by omega
      subst h; decide
    rcases m with _|m
    · rcases h with _|h
      · decide
      have : h=0 := by omega
      subst h; decide
    cases h with
    | zero => simp [supportCount]
    | succ h =>
      have enough := ih m (by omega) h (by omega)
      simp only [supportCount]
      omega

theorem sign_choices_lower (m h : Nat) (room : 2*h ≤ m+1) :
    2^h ≤ (layer m h).length := by
  rw [layer_length,layer_signed_count]
  have hpos := support_positive m h room
  have t := Nat.mul_le_mul_left (2^h) (show 1 ≤ supportCount m h by omega)
  simpa using t

-- A feasible complete layer has at least 2^h slots.
#print axioms sign_choices_lower

private theorem findSome_covers {xs : List Int} {v : Int} {f : Int → Option Nat}
    (mem : v ∈ xs) (yes : f v ≠ none) : xs.findSome? f ≠ none := by
  simpa using (show ∃ x, x ∈ xs ∧ f x ≠ none from ⟨v,mem,yes⟩)

theorem pairSplit_covers {n h d : Nat} {u v : Int}
    (low : u ∈ layer (width n) (h/2))
    (high : v ∈ layer (width n) (h-h/2))
    (rep : (((CubeRootFactor.floorRoot n : Nat) : Int)-u-v).toNat = d)
    (big : 1 < d) (proper : d < n) (div : d ∣ n) : pairSplit n h ≠ none := by
  unfold pairSplit
  apply findSome_covers high
  unfold withBucket
  apply bucket_covers (v := d) (d := d) _ ⟨by omega,proper⟩ big div (Nat.dvd_refl d)
  apply List.mem_filter.mpr
  constructor
  · exact List.mem_map.mpr ⟨u,low,rep⟩
  · simp [show 1 ≤ d by omega,proper]

#print axioms pairSplit_covers
/-- A product of two primes has the same unordered prime pair at every proper split. -/
theorem prime_pair_side {p q d : Nat} (hp : CubeRootFactor.Prime p)
    (hq : CubeRootFactor.Prime q) (dvd : d ∣ p*q) (big : 1 < d) (proper : d < p*q) :
    d = p ∨ d = q := by
  obtain ⟨u,v,up,vq,eq⟩ := Nat.dvd_mul.mp dvd
  rcases hp.2 u up with hu|hu <;> rcases hq.2 v vq with hv|hv <;>
    simp_all

/-- Under the semiprime promise, a single proper split completes the factorization. -/
theorem sparse_semiprime_complete {p q d cap : Nat} (hp : CubeRootFactor.Prime p)
    (hq : CubeRootFactor.Prime q) (found : (split (p*q) cap).divisor = some d) :
    CubeRootFactor.product [d,(p*q)/d] = p*q ∧
         ∀ x ∈ [d,(p*q)/d], CubeRootFactor.Prime x := by
  obtain ⟨big,_,proper,dvd⟩ := split_sound found
  have ep : 0 < p := by have := hp.1; omega
  have eq : 0 < q := by have := hq.1; omega
  rcases prime_pair_side hp hq dvd (by omega) proper with r|r
  · subst d
    simp [Nat.mul_div_cancel_left _ ep,CubeRootFactor.product,hp,hq]
  · subst d
    simp [Nat.mul_div_cancel _ eq,CubeRootFactor.product,hp,hq,Nat.mul_comm]

#print axioms sparse_semiprime_complete

end StepFactor
