import Std

/-! Integer identities for the one-based rising rows of the prime-product triangle.
The prime enumeration is supplied as a parameter. Zero is the first prime index in
`primeAt`; row and column coordinates below are one-based. -/
namespace RSA.ToothGeometry

/-- Number of entries in rows of lengths 1 through n. -/
def triangle : Nat → Nat
  | 0 => 0
  | n+1 => triangle n + (n+1)

/-- r and c are one-based *prime ranks*, hence valid rows satisfy 1 ≤ c < r. -/
def index (r c : Nat) := triangle (r-2) + c
def term (primeAt : Nat → Nat) (r c : Nat) := primeAt (r-1) * primeAt (c-1)
def tip (primeAt : Nat → Nat) (r : Nat) := term primeAt r (r-1)
def depthBelowTip (r c : Nat) := r-1-c

theorem triangle_double (n : Nat) : 2 * triangle n = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [triangle, Nat.mul_add, Nat.succ_eq_add_one]
    rw [ih]
    grind

theorem adjacent_index (r c : Nat) : index r (c+1) = index r c + 1 := by
  simp [index, Nat.add_assoc]

theorem row_ends (n : Nat) : index (n+2) (n+1) = triangle (n+1) := by
  simp [index, triangle]

theorem vertices : index 6 4 = 14 ∧ 13*7 = 91 ∧ index 7 5 = 20 ∧ 17*11 = 187 := by decide

/-- L and R are nonnegative distances when A ≤ N ≤ B. -/
def leftDist (N A : Int) := N-A
def rightDist (N B : Int) := B-N

theorem edge_width (N P a b : Int) :
    leftDist N (P*a) + rightDist N (P*b) = P*(b-a) := by
  unfold leftDist rightDist
  grind

theorem shifted_distances (N P a b h : Int) :
    leftDist (N+h) (P*a) = leftDist N (P*a)+h ∧
    rightDist (N+h) (P*b) = rightDist N (P*b)-h := by
  unfold leftDist rightDist
  omega

theorem crossing_fraction (N A width u v : Int) (h : (N-A)*v = u*width) :
    v*N = v*A + u*width := by grind

theorem left_remainder (N P a : Nat) (ha : a ≤ N/P) :
    N - P*a = N%P + P*(N/P-a) := by
  have h := Nat.mod_add_div N P
  have e := Nat.sub_add_cancel ha
  have h' : P*(N/P-a) + P*a = P*(N/P) := by rw [← Nat.mul_add, e]
  omega

/-- Exact mask on the interior of a row edge, after suppressing duplicate endpoints. -/
def white (N P a b : Nat) : Prop := P*a < N ∧ N < P*b
def black (N P : Nat) (columns : List Nat) : Prop := ∃ c ∈ columns, N = P*c

theorem open_edge_excludes_vertex (P a b c N : Nat) (hP : 0 < P)
    (h : white N P a b) (cut : c ≤ a ∨ b ≤ c) : N ≠ P*c := by
  rcases h with ⟨hl, hr⟩
  rcases cut with h | h
  · have h' := Nat.mul_le_mul_left P h
    omega
  · have h' := Nat.mul_le_mul_left P h
    omega

theorem black_implies_divides {N P : Nat} {columns : List Nat}
    (h : black N P columns) : P ∣ N := by
  obtain ⟨c, _, eq⟩ := h
  exact ⟨c, eq⟩

theorem fixed_row_box (P a b low high : Nat) (h₁ : P*a < low) (h₂ : high < P*b)
    (N : Nat) (h : low ≤ N ∧ N ≤ high) : white N P a b := by
  unfold white
  omega

theorem factor_parabola (m d : Int) : (m-d)*(m+d) + d^2 = m^2 := by grind
theorem weighted_parabola (a b p q : Int) :
    (a*p+b*q)^2 - 4*(a*b)*(p*q) = (a*p-b*q)^2 := by grind

theorem offset_identity (m s d n : Int) (h : m^2 = n+d^2) (hs : s^2 = n) :
    (m-s)*(m+s) = d^2 := by grind

/-- Rational form of the factor-band guarantee: a ≤ p ≤ b implies the true
log-ratio lies within log(b/a) of the reflected log-band estimate. The
cross-products express both inequalities before reflection. -/
theorem band_cross (a b p : Nat) (lo : a ≤ p) (hi : p ≤ b) :
    a*a ≤ p*p ∧ p*p ≤ b*b := ⟨Nat.mul_le_mul lo lo, Nat.mul_le_mul hi hi⟩

/-- A useful ratio from a productive reverse state, written without division. -/
theorem reverse_ratio_error (p q x y c t sign : Int)
    (h : p*(y+c*x)^2-q*y^2 = sign*c*t) :
    p*(y+c*x)^2 = q*y^2 + sign*c*t := by omega

theorem worked_reverse : 101*(5+2*1)^2 - 197*5^2 = 2*12 := by decide

end RSA.ToothGeometry
