import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace SemiprimeRank

/-- No floating-point rounding at a square. -/
def ceilSqrt (n : ℕ) := n.sqrt + (if n.sqrt^2 < n then 1 else 0)
def exponentAt (N a b : ℕ) := a*N+b-ceilSqrt (4*N*a*b)
def triangleRows (Q : ℕ) := (List.range Q).flatMap fun j =>
  (List.range (j+2)).map fun i => (j+1+i,j+1)
def rankCount (N Q h : ℕ) := ((triangleRows Q).filter fun (a,b) => exponentAt N a b ≤ h).length

theorem triangleSize (Q : ℕ) : 2*(triangleRows Q).length = Q*(Q+3) := by
  induction Q with
  | zero => decide
  | succ Q ih =>
    simp only [triangleRows, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_append, List.length_map, List.length_singleton, List.length_range] at *
    nlinarith

def completedRows (Q u : ℕ) : ℕ :=
  let t := min (2*Q) u
  let s := min t Q
  s*(s+1)/2+(t-s)*Q+t-(t+1)^2/4

/-- Sum of the upper column indices and sum of the lower endpoints. -/
def upperSum (Q : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => upperSum Q t + min (t+1) Q

def lowerSum : ℕ → ℕ
  | 0 => 0
  | t+1 => lowerSum t + (t+2)/2

theorem lowerClosed (t : ℕ) : lowerSum t = (t+1)^2/4 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [lowerSum, ih]
    let v := t/2
    have hh : t=2*v ∨ t=2*v+1 := by dsimp [v]; omega
    rcases hh with he|he <;> rw [he] <;> ring_nf <;> omega

theorem upperClosed (Q t : ℕ) :
    upperSum Q t = (min t Q)*(min t Q+1)/2 + (t-min t Q)*Q := by
  induction t with
  | zero => simp [upperSum]
  | succ t ih =>
    rw [upperSum,ih]
    by_cases h : t<Q
    · simp only [min_eq_left (Nat.le_of_lt h), Nat.sub_self, Nat.zero_mul, Nat.add_zero]
      rw [min_eq_left (by omega : t+1≤Q)]
      simp only [Nat.sub_self,Nat.zero_mul,Nat.add_zero]
      ring_nf
      omega
    · have h₁ : Q≤t := by omega
      have h₂ : Q≤t+1 := by omega
      simp only [min_eq_right h₁, min_eq_right h₂]
      rw [show t+1-Q=(t-Q)+1 by omega,Nat.add_mul,Nat.one_mul]
      omega

theorem completedRowsSum (Q u : ℕ) :
    let t := min (2*Q) u
    completedRows Q u = upperSum Q t+t-lowerSum t := by
  dsimp only
  rw [upperClosed,lowerClosed]
  rfl

def prefixFast (N Q h : ℕ) : ℕ :=
  let k := h/N
  let a := k+1
  let b₀ := a*N+h+2-ceilSqrt (4*a*N*(h+1))
  completedRows Q k + if 2*Q ≤ k then 0 else (min a Q+1)-max ((a+1)/2) b₀

/-- Criterion at the only partial row, with r=√(aN), u=√b, v=√(h+1). -/
theorem partialRow {r u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ub : u ≤ r) (vb : v ≤ r) :
    (r-u)^2 < v^2 ↔ (r-v)^2 < u^2 := by
  rw [sq_lt_sq₀ (sub_nonneg.mpr ub) hv, sq_lt_sq₀ (sub_nonneg.mpr vb) hu]
  constructor <;> intro h <;> linarith

theorem ltCeilSqrt (j n : ℕ) : j < ceilSqrt n ↔ j^2<n := by
  unfold ceilSqrt
  split_ifs with h
  · simp only [Nat.lt_succ_iff, Nat.le_sqrt']
    constructor
    · intro hj
      by_cases hjs : j = n.sqrt
      · simpa [hjs] using h
      · have hj' : j ≤ n.sqrt := Nat.le_sqrt'.mpr hj
        have hj'' : j < n.sqrt := by omega
        exact lt_trans (Nat.pow_lt_pow_left hj'' (by decide)) h
    · exact Nat.le_of_lt
  · have hn := Nat.sqrt_le' n
    have he : n.sqrt^2=n := by omega
    rw [Nat.add_zero]
    conv_rhs => rw [← he]
    exact (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).symm

/-- The exact integer comparison in the sole partial row (H=h+1). The two
strict inequalities handle both perfect-square boundaries and adjacent ties. -/
theorem partialRowInteger {A b H : ℕ} (hb : b ≤ A) (hH : H ≤ A) :
    A+b-H < ceilSqrt (4*A*b) ↔ A+H-b < ceilSqrt (4*A*H) := by
  rw [ltCeilSqrt,ltCeilSqrt]
  have h₁ : H ≤ A+b := by omega
  have h₂ : b ≤ A+H := by omega
  zify [h₁,h₂]
  constructor <;> intro h <;> nlinarith only [h]

theorem firstPartialIndex {A b h : ℕ} (hb : b ≤ A) (hh : h+1 ≤ A) :
    A+b-ceilSqrt (4*A*b) ≤ h ↔
    A+h+2-ceilSqrt (4*A*(h+1)) ≤ b := by
  have eq := partialRowInteger hb hh
  omega

/-- Upper bound for a ceiling square root from an integral square. -/
theorem ceilLe {n z : ℕ} (h : n ≤ z^2) : ceilSqrt n ≤ z := by
  by_contra! hh
  exact (not_lt_of_ge h) ((ltCeilSqrt z n).mp hh)

/-- All exponents on an admissible row lie strictly between consecutive
multiples of N. This isolates the only row where a cutoff can be partial. -/
theorem rowBounds {N Q a b : ℕ} (hN : 8*Q^2≤N)
    (ha : a≤2*Q) (hb : 1≤b) (hq : b≤Q) (hba : b≤a) :
    (a-1)*N<exponentAt N a b ∧ exponentAt N a b<a*N := by
  have hab : 4*a*b ≤ 8*Q^2 := by
    nlinarith only [Nat.mul_le_mul ha hq]
  have cap : ceilSqrt (4*N*a*b)≤N := ceilLe (by
    nlinarith only [Nat.mul_le_mul_left N (hab.trans hN)])
  have hNpos : 1≤N := by nlinarith [Nat.mul_self_le_mul_self hq]
  have hlow : b < ceilSqrt (4*N*a*b) := (ltCeilSqrt ..).2 (by
    have hp : 1 ≤ a*b := Nat.mul_le_mul (by omega : 1≤a) hb
    nlinarith only [Nat.mul_le_mul_right b hba, Nat.mul_le_mul_right (a*b) hNpos, hp])
  have hmul := Nat.sub_mul a 1 N
  have hmax := Nat.mul_le_mul_right N (show 1≤a by omega)
  simp only [Nat.one_mul] at hmul hmax
  unfold exponentAt
  omega

/-- Direct finite-set semantics of the number of qualifying entries through row t. -/
def rowsThrough (N Q h : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => rowsThrough N Q h t +
    ((Finset.Icc ((t+2)/2) (min (t+1) Q)).filter (fun b => exponentAt N (t+1) b ≤ h)).card

def fullSize (Q t : ℕ) := upperSum Q t+t-lowerSum t

theorem validWidth {Q t : ℕ} (ht : t≤2*Q) : lowerSum t ≤ upperSum Q t+t := by
  induction t with
  | zero => simp [lowerSum,upperSum]
  | succ t ih =>
    have := ih (by omega)
    simp only [upperSum,lowerSum]
    omega

theorem fullStep {Q t : ℕ} (ht : t+1≤2*Q) :
    fullSize Q (t+1)=fullSize Q t+(min (t+1) Q+1-(t+2)/2) := by
  have := validWidth (show t≤2*Q by omega)
  simp only [fullSize,lowerSum,upperSum]
  omega

def partialSize (N Q h a : ℕ) :=
  min a Q+1-max ((a+1)/2) (a*N+h+2-ceilSqrt (4*a*N*(h+1)))

theorem fastCountCorrect {N Q h : ℕ} (nPos : 0<N) (hN : 8*Q^2≤N) :
    rowsThrough N Q h (2*Q)=prefixFast N Q h := by
  let k := h/N
  have lo : k*N≤h := Nat.div_mul_le_self h N
  have hi : h<(k+1)*N := by simpa [k,Nat.mul_comm] using (Nat.lt_mul_div_succ h nPos)
  have calcRows (t : ℕ) (ht : t≤2*Q) : rowsThrough N Q h t =
      if t≤k then fullSize Q t else fullSize Q k + partialSize N Q h (k+1) := by
    induction t with
    | zero => simp [rowsThrough,fullSize,upperSum,lowerSum]
    | succ t ih =>
      rw [rowsThrough,ih (by omega)]
      let row := Finset.Icc ((t+2)/2) (min (t+1) Q)
      have rb (b : ℕ) (hm : b ∈ row) :
          t*N < exponentAt N (t+1) b ∧ exponentAt N (t+1) b < (t+1)*N := by
        obtain ⟨lb,ub⟩ := Finset.mem_Icc.mp hm
        exact rowBounds hN ht (by omega) (le_trans ub (min_le_right ..)) (le_trans ub (min_le_left ..))
      by_cases before : t+1≤k
      · rw [ite_eq_left before,ite_eq_left (by omega),fullStep ht]
        have same : row.filter (fun b => exponentAt N (t+1) b≤h) = row := by
          apply Finset.filter_eq_self.mpr
          intro b hb
          exact (rb b hb).2.le.trans ((Nat.mul_le_mul_right N before).trans lo)
        change _+(row.filter _).card=_
        rw [same,Nat.card_Icc]
      · rw [ite_eq_right before]
        by_cases edge : t=k
        · subst t
          rw [ite_eq_left (by omega)]
          apply congrArg (fullSize Q k + ·)
          let b₀ := (k+1)*N+h+2-ceilSqrt (4*(k+1)*N*(h+1))
          have same : row.filter (fun b => exponentAt N (k+1) b≤h) =
              Finset.Icc (max ((k+2)/2) b₀) (min (k+1) Q) := by
            ext b
            simp only [Finset.mem_filter,Finset.mem_Icc,row, max_le_iff]
            by_cases ub : b≤min (k+1) Q
            · have ba : b ≤ (k+1)*N := le_trans (le_trans ub (min_le_left ..)) (by
                simpa using Nat.mul_le_mul_left (k+1) (show 1≤N by omega))
              have pivot := firstPartialIndex ba (show h+1≤(k+1)*N by omega)
              simp only [exponentAt, ← Nat.mul_assoc] at *
              dsimp [b₀]
              rw [show 4*N*(k+1)*b = 4*(k+1)*N*b by ring]
              omega
            · simp [ub]
          change (row.filter _).card=_
          rw [same,Nat.card_Icc]
          rfl
        · rw [ite_eq_right (by omega)]
          have away : row.filter (fun b => exponentAt N (t+1) b≤h) = ∅ := by
            apply Finset.filter_eq_empty_iff.mpr
            intro b hb
            have := (rb b hb).1
            have z := Nat.mul_le_mul_right N (show k+1≤t by omega)
            omega
          change _+(row.filter _).card=_
          rw [away]; simp
  rw [calcRows _ le_rfl]
  unfold prefixFast
  change (if 2*Q≤k then _ else _) = completedRows Q k + (if 2*Q≤k then 0 else _)
  rw [completedRowsSum]
  by_cases hcut : 2*Q≤k
  · simp [hcut,fullSize]
  · simp [hcut,min_eq_right (le_of_not_ge hcut),fullSize,partialSize]; rfl

theorem collision (p q a b F : ℤ) :
  (a*(p*q)+b-F)-(a*q+b*p-F)=(p-1)*(a*q-b) := by ring

theorem boundary667 : rankCount 667 6 3107=9 ∧ rankCount 667 6 3108=10 ∧
    prefixFast 667 6 3107=9 ∧ prefixFast 667 6 3108=10 := by decide +kernel

def goodPairs (p q Q : ℕ) := (triangleRows Q).filter fun (a,b) =>
  (Q+1)*((a*q-b*p)+(b*p-a*q)) ≤ q

theorem oppositeBranches :
    2539*2029=5151631 ∧ 2699*1933=5217167 ∧
    Nat.xor 5151631 5217167=2^16 ∧ goodPairs 2539 2029 6=[(5,4)] ∧
    goodPairs 2699 1933 6=[(7,5)] ∧
    rankCount 5151631 6 (exponentAt 5151631 5 4)=10 ∧
    rankCount 5217167 6 (exponentAt 5217167 7 5)=17 := by decide +kernel

/-- Rational exponent arithmetic for supplied ratio information. -/
noncomputable def ratioCost (e : ℝ) := max 0 (min ((1-3*e)/5) (1/4-e))
theorem ratioBranches (e : ℝ) :
  (e ≤ 1/8 → ratioCost e = (1-3*e)/5) ∧
  (1/8 ≤ e → e ≤ 1/4 → ratioCost e = 1/4-e) ∧
  (1/4 ≤ e → ratioCost e = 0) := by
  unfold ratioCost
  refine ⟨fun h => ?_, fun h k => ?_, fun h => ?_⟩
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  · apply max_eq_left
    exact le_trans (min_le_right _ _) (by linarith)

theorem hintSixth : ratioCost (1/18) = 1/6 ∧
    (2/9-1/18:ℝ)=1/6 ∧ (1/2-3/2*(2/9):ℝ)=1/6 ∧ (1/18+1/12:ℝ)=5/36 := by
  norm_num [ratioCost]

theorem coverBarrier {a b : ℝ} (h : 1 ≤ a+2*b) : 1/6 ≤ max a b/2 := by
  have := le_max_left a b
  have := le_max_right a b
  linarith

theorem fourCorners (a b c d : ℝ) :
    a*c+b*d-a*d-b*c=(a-b)*(c-d) := by ring

theorem additiveError {e₁ e₂ e₃ e₄ E : ℝ}
    (h₁ : |e₁|≤E) (h₂ : |e₂|≤E) (h₃ : |e₃|≤E) (h₄ : |e₄|≤E) :
    |e₁+e₂-e₃-e₄| ≤ 4*E := by
  rw [abs_le] at *
  constructor <;> linarith

end SemiprimeRank
