import RSA.BoundedRecovery.Wheel

/-!
# A terminating finite Fermat scan with exact certificates

By Dom the Developer.

This specification uses Lean's total finite-list search and exact natural
square root. It verifies the mathematical scan, not Python code or a table's
byte representation. No primality test, asymptotic machine-time claim, or
cryptographic-scale experiment is encoded here.
-/

namespace RSA.BoundedRecovery

/-- Ceiling of the nonnegative square root, computed exactly. -/
def ceilSqrt (N : Nat) : Nat :=
  let r := N.sqrt
  if r*r = N then r else r+1

theorem sqrt_square (y : Nat) : (y*y).sqrt = y := by
  have lo := Nat.sqrt_le (y*y)
  have hi := Nat.lt_succ_sqrt (y*y)
  have hle := Nat.mul_self_le_mul_self_iff.mp lo
  have hlt := Nat.mul_self_lt_mul_self_iff.mp hi
  omega

theorem ceilSqrt_square_bound (N : Nat) : N ≤ ceilSqrt N * ceilSqrt N := by
  have hi := Nat.lt_succ_sqrt N
  simp only [Nat.succ_eq_add_one] at hi
  simp only [ceilSqrt]
  split
  · omega
  · omega

/-- Minimality proves the scan begins no later than any true midpoint. -/
theorem ceilSqrt_minimal (N x : Nat) (hsquare : N ≤ x*x) : ceilSqrt N ≤ x := by
  have lo := Nat.sqrt_le N
  have rootLe : N.sqrt ≤ x := Nat.mul_self_le_mul_self_iff.mp (Nat.le_trans lo hsquare)
  simp only [ceilSqrt]
  split
  · exact rootLe
  · rename_i hne
    by_cases heq : N.sqrt = x
    · subst x
      omega
    · omega

/-- The standard public upper midpoint bound from a positive smaller-factor bound. -/
def midpointStop (N qlo : Nat) : Nat := (N/qlo+qlo)/2

theorem midpoint_stop_complete (N p q qlo : Nat)
    (hqlo : 0 < qlo) (hlo : qlo ≤ q) (horder : q ≤ p) (hprod : N = p*q) :
    (p+q)/2 ≤ midpointStop N qlo := by
  have hp0 : qlo ≤ p := by omega
  have hp : p = p-qlo+qlo := by omega
  have hq : q = q-qlo+qlo := by omega
  have hsum : p+q-qlo = (p-qlo)+(q-qlo)+qlo := by omega
  have identity : (p-qlo)*(q-qlo)+(p+q-qlo)*qlo = N := by
    calc
      _ = (p-qlo+qlo)*(q-qlo+qlo) := by rw [hsum]; grind
      _ = N := by rw [← hp, ← hq, ← hprod]
  have hbound : (p+q-qlo)*qlo ≤ N := by omega
  have hdiv := (Nat.le_div_iff_mul_le hqlo).2 hbound
  dsimp [midpointStop]
  omega

/-- A midpoint passes exactly when its integer square root is an exact square
gap and gives a nontrivial smaller factor. The sign check prevents truncated
natural subtraction from fabricating a square gap. -/
def midpointAccept (N x : Nat) : Bool :=
  let gap := x*x-N
  let y := gap.sqrt
  decide (N ≤ x*x ∧ y*y = gap ∧ 2 ≤ x-y)

def midpointFactors (N x : Nat) : Nat × Nat :=
  let y := (x*x-N).sqrt
  (x+y,x-y)

theorem midpointAccept_iff (N x : Nat) :
    midpointAccept N x = true ↔
      N ≤ x*x ∧ (x*x-N).sqrt * (x*x-N).sqrt = x*x-N ∧
      2 ≤ x-(x*x-N).sqrt := by
  simp [midpointAccept]

/-- Every accepted candidate gives an ordered nontrivial ordinary product. -/
theorem midpoint_accept_sound (N x : Nat) (hit : midpointAccept N x = true) :
    let pair := midpointFactors N x
    2 ≤ pair.2 ∧ pair.2 ≤ pair.1 ∧ pair.1*pair.2=N := by
  obtain ⟨hN,hgap,hsmall⟩ := (midpointAccept_iff N x).1 hit
  let y := (x*x-N).sqrt
  change 2 ≤ x-y ∧ x-y ≤ x+y ∧ (x+y)*(x-y)=N
  have hy : y ≤ x := by dsimp [y]; omega
  have hx : x = (x-y)+y := by omega
  have hg : y*y+N = x*x := by dsimp [y]; omega
  refine ⟨hsmall, by omega, ?_⟩
  have identity : (x+y)*(x-y)+y*y=x*x := by
    have form (d y : Nat) : ((d+y)+y)*d+y*y=(d+y)*(d+y) := by grind
    have h := form (x-y) y
    simpa only [← hx] using h
  omega

/-- Natural midpoint coordinates for every ordered odd nontrivial factor pair. -/
theorem odd_midpoint_nat (N p q : Nat)
    (hp : p%2=1) (hq : q%2=1) (hlo : 2 ≤ q) (horder : q ≤ p)
    (hprod : N=p*q) :
    let x := (p+q)/2
    let y := (p-q)/2
    x-y=q ∧ x+y=p ∧ y*y+N=x*x := by
  dsimp
  have hm : (p+q)/2-(p-q)/2=q := by omega
  have ha : (p+q)/2+(p-q)/2=p := by omega
  have hx : (p+q)/2 = (p-q)/2+q := by omega
  have pp : p = 2*((p-q)/2)+q := by omega
  refine ⟨hm,ha,?_⟩
  rw [hprod,hx,pp]
  grind

/-- The actual exact-square predicate accepts the true odd-factor midpoint. -/
theorem true_midpoint_accepted (N p q : Nat)
    (hp : p%2=1) (hq : q%2=1) (hlo : 2 ≤ q) (horder : q ≤ p)
    (hprod : N=p*q) : midpointAccept N ((p+q)/2) = true := by
  obtain ⟨hm,_,hgap⟩ := odd_midpoint_nat N p q hp hq hlo horder hprod
  have hg : ((p+q)/2)*((p+q)/2)-N = ((p-q)/2)*((p-q)/2) := by omega
  apply (midpointAccept_iff N ((p+q)/2)).2
  rw [hg, sqrt_square]
  exact ⟨by omega, rfl, by omega⟩

theorem true_midpoint_passes_wheel (N p q : Nat)
    (hp : p%2=1) (hq : q%2=1) (hlo : 2 ≤ q) (horder : q ≤ p)
    (hprod : N=p*q) : wheelAllowed N 128 ((p+q)/2) = true := by
  have hg := (odd_midpoint_nat N p q hp hq hlo horder hprod).2.2
  have hgi : (((p-q)/2 : Nat) : Int)*((p-q)/2 : Nat)+N =
      (((p+q)/2 : Nat) : Int)*((p+q)/2 : Nat) := by exact_mod_cast hg
  apply square_passes_wheel N 128 ((p+q)/2) (((p-q)/2 : Nat) : Int) (by decide)
  omega

/-- The generated closed interval contains the true midpoint. -/
theorem true_midpoint_in_bounds (N p q qlo : Nat)
    (hp : p%2=1) (hq : q%2=1) (hlo : 2 ≤ q) (horder : q ≤ p)
    (hprod : N=p*q) (hqlopos : 0 < qlo) (hqlo : qlo ≤ q) :
    ceilSqrt N ≤ (p+q)/2 ∧ (p+q)/2 ≤ midpointStop N qlo := by
  have hg := (odd_midpoint_nat N p q hp hq hlo horder hprod).2.2
  exact ⟨ceilSqrt_minimal N ((p+q)/2) (by omega),
    midpoint_stop_complete N p q qlo hqlopos hqlo horder hprod⟩

/-- Total finite scan of the mathematical candidate interval. `find?` returns
the first admitted exact certificate. Lean checks termination structurally. -/
def finiteFermatScan (N s W : Nat) : Option Nat :=
  ((List.range W).map fun i => s+i).find? fun x =>
    wheelAllowed N 128 x && midpointAccept N x

theorem finite_scan_sound (N s W x : Nat) (found : finiteFermatScan N s W = some x) :
    s ≤ x ∧ x < s+W ∧
      let pair := midpointFactors N x
      2 ≤ pair.2 ∧ pair.2 ≤ pair.1 ∧ pair.1*pair.2=N := by
  have hit := List.find?_some found
  have mem := List.mem_of_find?_eq_some found
  obtain ⟨i,hi,hix⟩ := List.mem_map.mp mem
  have hir := List.mem_range.mp hi
  have ha : midpointAccept N x = true := by
    simpa using (show wheelAllowed N 128 x = true ∧ midpointAccept N x = true by simpa using hit).2
  exact ⟨by omega, by omega, midpoint_accept_sound N x ha⟩

/-- Any admitted certificate in the interval ensures the finite scan succeeds. -/
theorem finite_scan_complete (N s W x : Nat) (lo : s ≤ x) (hi : x < s+W)
    (wheel : wheelAllowed N 128 x = true) (accept : midpointAccept N x = true) :
    (finiteFermatScan N s W).isSome = true := by
  apply List.find?_isSome.mpr
  refine ⟨x, ?_, ?_⟩
  · apply List.mem_map.mpr
    exact ⟨x-s, List.mem_range.mpr (by omega), by omega⟩
  · simp [wheel,accept]

/-- End-to-end success of the total finite mathematical scan at its exact
ceiling-square-root start and public smaller-factor upper stop. -/
theorem bounded_fermat_complete (N p q qlo : Nat)
    (hp : p%2=1) (hq : q%2=1) (hlo : 2 ≤ q) (horder : q ≤ p)
    (hprod : N=p*q) (hqlopos : 0 < qlo) (hqlo : qlo ≤ q) :
    (finiteFermatScan N (ceilSqrt N)
      (midpointStop N qlo+1-ceilSqrt N)).isSome = true := by
  obtain ⟨lo,hi⟩ := true_midpoint_in_bounds N p q qlo hp hq hlo horder hprod hqlopos hqlo
  apply finite_scan_complete N (ceilSqrt N) _ ((p+q)/2) lo (by omega)
  · exact true_midpoint_passes_wheel N p q hp hq hlo horder hprod
  · exact true_midpoint_accepted N p q hp hq hlo horder hprod

/-- The fixed wheel retains linear square-test dependence on the actual distance
to the true midpoint. These are explicit all-input constants, not observations. -/
theorem true_midpoint_test_bounds (N p q : Nat)
    (hp : p%2=1) (hq : q%2=1) (hlo : 2 ≤ q) (horder : q ≤ p)
    (hprod : N=p*q) :
    let D := (p+q)/2-ceilSqrt N
    D+1 ≤ 256*count (wheelAllowed N 128) (ceilSqrt N) (D+1) ∧
      count (wheelAllowed N 128) (ceilSqrt N) (D+1) ≤ D+1 := by
  have hg := (odd_midpoint_nat N p q hp hq hlo horder hprod).2.2
  have lo : ceilSqrt N ≤ (p+q)/2 := ceilSqrt_minimal N ((p+q)/2) (by omega)
  dsimp
  apply wheel_uniform_count_bounds N (ceilSqrt N) _ (by omega)
  have endpoint : ceilSqrt N+(((p+q)/2-ceilSqrt N+1)-1)=(p+q)/2 := by omega
  rw [endpoint]
  exact true_midpoint_passes_wheel N p q hp hq hlo horder hprod

/-- The same true-answer interval has no more wheel square tests than parity
square tests, for every ordered odd nontrivial factor pair. -/
theorem true_midpoint_count_le_parity (N p q : Nat)
    (hp : p%2=1) (hq : q%2=1) (_hlo : 2 ≤ q) (_horder : q ≤ p)
    (hprod : N=p*q) :
    let W := (p+q)/2-ceilSqrt N+1
    count (wheelAllowed N 128) (ceilSqrt N) W ≤
      count (parityAllowed N) (ceilSqrt N) W := by
  apply wheel_count_le_parity
  have oddNat : N%2=1 := by rw [hprod,Nat.mul_mod,hp,hq]
  exact_mod_cast oddNat

/-- The paper's public smaller-factor lower bound, rounded to the next odd value. -/
def publicOddLower (N ell h : Nat) : Nat :=
  let lower := max ell ((N+h-1)/h)
  lower+(1-lower%2)

/-- The rounded public lower bound is positive and cannot pass the true odd
smaller factor. Its hypotheses are factor-size bounds, not a supplied divisor. -/
theorem public_odd_lower_valid (N p q ell h : Nat)
    (hp0 : 0 < p) (hell : 0 < ell) (hqell : ell ≤ q) (hph : p ≤ h)
    (hqodd : q%2=1) (hprod : N=p*q) :
    0 < publicOddLower N ell h ∧ publicOddLower N ell h ≤ q := by
  have hh : 0 < h := by omega
  have product : N ≤ q*h := by
    rw [hprod]
    have bound := Nat.mul_le_mul_right q hph
    grind
  have ceille : (N+h-1)/h ≤ q := (Nat.div_le_iff_le_mul hh).2 (by omega)
  have lowerle : max ell ((N+h-1)/h) ≤ q := by omega
  have lowerpos : 0 < max ell ((N+h-1)/h) := by omega
  dsimp [publicOddLower]
  omega

/-- Exact finite scan using only the target and public factor-size bounds. -/
def publicFermatScan (N ell h : Nat) : Option Nat :=
  finiteFermatScan N (ceilSqrt N)
    (midpointStop N (publicOddLower N ell h)+1-ceilSqrt N)

/-- Composition of the public lower bound, inclusive stop, residue coverage,
and exact-square scan. No midpoint or divisor is supplied to the scan. -/
theorem public_fermat_complete (N p q ell h : Nat)
    (hp : p%2=1) (hq : q%2=1) (hlo : 2 ≤ q) (horder : q ≤ p)
    (hprod : N=p*q) (hell : 0 < ell) (hqell : ell ≤ q) (hph : p ≤ h) :
    (publicFermatScan N ell h).isSome = true := by
  obtain ⟨positive,bound⟩ := public_odd_lower_valid N p q ell h (by omega)
    hell hqell hph hq hprod
  exact bounded_fermat_complete N p q (publicOddLower N ell h)
    hp hq hlo horder hprod positive bound

/-- Every returned value of the public finite scan certifies an ordinary product. -/
theorem public_fermat_sound (N ell h x : Nat)
    (found : publicFermatScan N ell h = some x) :
    let pair := midpointFactors N x
    2 ≤ pair.2 ∧ pair.2 ≤ pair.1 ∧ pair.1*pair.2=N := by
  exact (finite_scan_sound N _ _ x found).2.2

/-- Every certificate accepted by the exact predicate passes the wheel. -/
theorem accepted_passes_wheel (N x : Nat) (hit : midpointAccept N x = true) :
    wheelAllowed N 128 x = true := by
  obtain ⟨hN,hgap,_⟩ := (midpointAccept_iff N x).1 hit
  let y := (x*x-N).sqrt
  have gapNat : y*y+N=x*x := by dsimp [y]; omega
  have gapInt : (y : Int)*y+N=(x : Int)*x := by exact_mod_cast gapNat
  apply square_passes_wheel N 128 x (y : Int) (by decide)
  omega

/-- The wheel changes neither the first accepted midpoint nor failure. -/
theorem finite_scan_eq_unfiltered (N s W : Nat) :
    finiteFermatScan N s W =
      ((List.range W).map fun i => s+i).find? (midpointAccept N) := by
  unfold finiteFermatScan
  apply congrArg (fun f : Nat → Bool => ((List.range W).map fun i => s+i).find? f)
  funext x
  cases ha : midpointAccept N x with
  | false => simp
  | true => simp [accepted_passes_wheel N x ha]

/-- Parity-only scan of the same mathematical interval. -/
def parityFermatScan (N s W : Nat) : Option Nat :=
  ((List.range W).map fun i => s+i).find? fun x =>
    parityAllowed N x && midpointAccept N x

/-- Parity also preserves the first exact certificate on odd targets. -/
theorem parity_scan_eq_unfiltered (N s W : Nat) (hodd : (N : Int)%2=1) :
    parityFermatScan N s W =
      ((List.range W).map fun i => s+i).find? (midpointAccept N) := by
  unfold parityFermatScan
  apply congrArg (fun f : Nat → Bool => ((List.range W).map fun i => s+i).find? f)
  funext x
  cases ha : midpointAccept N x with
  | false => simp
  | true =>
      have parity := wheel_implies_parity N x hodd (accepted_passes_wheel N x ha)
      simp [parity]

/-- Both finite traversals return exactly the same first certificate, with no
primality or uniqueness assumption. -/
theorem wheel_parity_same_answer (N s W : Nat) (hodd : (N : Int)%2=1) :
    finiteFermatScan N s W = parityFermatScan N s W := by
  rw [finite_scan_eq_unfiltered, parity_scan_eq_unfiltered N s W hodd]

/-- Exact square tests made through the wheel scan's first answer, or through
the whole interval when it has no answer. Screening overhead is not counted. -/
def wheelSquareTests (N s W : Nat) : Nat :=
  match finiteFermatScan N s W with
  | some x => count (wheelAllowed N 128) s (x+1-s)
  | none => count (wheelAllowed N 128) s W

/-- Corresponding square-test count for parity-only Fermat. -/
def paritySquareTests (N s W : Nat) : Nat :=
  match parityFermatScan N s W with
  | some x => count (parityAllowed N) s (x+1-s)
  | none => count (parityAllowed N) s W

/-- Formal square-test domination of the complete finite mathematical scans,
including early stopping and the no-answer case. -/
theorem finite_scan_square_test_domination (N s W : Nat) (hodd : (N : Int)%2=1) :
    wheelSquareTests N s W ≤ paritySquareTests N s W := by
  unfold wheelSquareTests paritySquareTests
  rw [wheel_parity_same_answer N s W hodd]
  cases parityFermatScan N s W <;> exact wheel_count_le_parity N _ _ hodd

/-- Kernel-checked equality example for the complete scans and decoded factors. -/
theorem finite_scan_example_35 :
    finiteFermatScan 35 6 1 = some 6 ∧ midpointFactors 35 6 = (7,5) ∧
      wheelSquareTests 35 6 1 = 1 ∧ paritySquareTests 35 6 1 = 1 := by
  decide

/-- Kernel-checked strict example for the complete scans and decoded factors. -/
theorem finite_scan_example_8509 :
    finiteFermatScan 8509 93 5 = some 97 ∧ midpointFactors 8509 97 = (127,67) ∧
      wheelSquareTests 8509 93 5 = 2 ∧ paritySquareTests 8509 93 5 = 3 := by
  decide +kernel

/-- A strict improvement claim on every odd input and nonempty interval is false. -/
theorem no_universal_strict_square_test_gain :
    ¬ (∀ (N s W : Nat), (N : Int)%2=1 → 0<W →
      wheelSquareTests N s W < paritySquareTests N s W) := by
  intro claim
  have h := claim 35 6 1 (by decide) (by decide)
  have ex := finite_scan_example_35
  omega

/-- The paper's same-width public interval, with factor width supplied as a
public parameter. No factor value is supplied to the scan. -/
def sameWidthFermatScan (N n : Nat) : Option Nat :=
  publicFermatScan N (2^(n-1)) (2^n-1)

/-- The complete width-bounded mathematical scan succeeds for every ordered
odd factor pair satisfying those width bounds. -/
theorem same_width_fermat_complete (N p q n : Nat)
    (hp : p%2=1) (hq : q%2=1) (hlo : 2 ≤ q) (horder : q ≤ p)
    (hprod : N=p*q) (hqwidth : 2^(n-1) ≤ q) (hpwidth : p < 2^n) :
    (sameWidthFermatScan N n).isSome = true := by
  exact public_fermat_complete N p q (2^(n-1)) (2^n-1)
    hp hq hlo horder hprod (Nat.pow_pos (by decide)) hqwidth (by omega)

end RSA.BoundedRecovery
