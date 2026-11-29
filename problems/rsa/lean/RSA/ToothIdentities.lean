import Std

/-! Cross-multiplied formulas for the quadratic sieve, square forms and
weighted levels. All sign conventions are explicit. -/
namespace RSA.ToothIdentities

def depth (N k x : Int) := x*x-k*N
theorem depth_congruence (N k x : Int) : N ∣ x*x-depth N k x := by
  exact ⟨k,by unfold depth; grind⟩

theorem parity_pair (L u v : Int) : (L*u)*(L*v) = L^2*(u*v) := by grind
theorem even_exponent (b : Nat) (e : Nat) : b^(2*e) = (b^e)^2 := by
  rw [Nat.mul_comm 2 e, Nat.pow_mul]

theorem multiply_congruences (N x y A B : Int)
    (h₁ : N ∣ x*x-A) (h₂ : N ∣ y*y-B) : N ∣ (x*y)^2-A*B := by
  obtain ⟨u,hu⟩ := h₁
  obtain ⟨v,hv⟩ := h₂
  refine ⟨u*y*y+A*v,?_⟩
  have e₁ := congrArg (fun e : Int => e*y*y) hu
  have e₂ := congrArg (fun e : Int => A*e) hv
  grind

theorem gcd_certificate (N x y : Int) (h : N ∣ x*x-y*y) : N ∣ (x-y)*(x+y) := by
  have e : (x-y)*(x+y) = x*x-y*y := by grind
  rw [e]; exact h

/-- Two signed roots mod pq, viewed componentwise. -/
theorem mixed_sign (p q x y : Int) (hp : p ∣ x-y) (hq : q ∣ x+y) :
    p*q ∣ x*x-y*y := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hq
  refine ⟨a*b,?_⟩
  calc
    x*x-y*y = (x-y)*(x+y) := by grind
    _ = p*q*(a*b) := by rw [ha,hb]; grind

theorem carry_expansion (M a b : Int) :
    (M-a)*(M-b) = M^2-M*(a+b)+a*b := by grind

theorem carry_levels (M a b j u v : Int) (hM : M ≠ 0)
    (hn : (M-a)*(M-b) = M*u+v) (hcarry : a*b = M*j+v) :
    a+b = M-u+j := by
  have e : M*((a+b)-(M-u+j)) = 0 := by grind
  have f := Int.mul_eq_zero.mp e
  omega

theorem fermat_front (N s m d : Nat) (h₁ : s*s < N) (h₂ : N < (s+1)^2)
    (h : m*m = N+d*d) : (m = s+1 ↔ d*d ≤ 2*s) := by
  constructor
  · intro he
    subst m
    grind
  · intro hd
    by_cases hlow : m ≤ s
    · have e := Nat.mul_le_mul hlow hlow
      omega
    · by_cases hhigh : s+2 ≤ m
      · have e := Nat.mul_le_mul hhigh hhigh
        grind
      · omega

/-- One integral shear in a square-form walk. -/
def form (Q P U x y : Int) := Q*x*x+2*P*x*y-U*y*y
theorem reverse_shear (Q P U b x y : Int) :
    form (U+2*b*P-b^2*Q) (b*Q-P) Q y (x+b*y) = -form Q P U x y := by
  unfold form
  grind

theorem terminal_error (p q c U x y e : Int) (hU : c*U=q-p)
    (h : form (c*p) p U x y = e) : p*(y+c*x)^2-q*y^2=c*e := by
  unfold form at h
  have h₁ := congrArg (fun v : Int => c*v) h
  have h₂ := congrArg (fun v : Int => v*y*y) hU
  grind

theorem weighted_strip (f g k j b c t : Int)
    (h : (b*j+c)^2*f-b^2*k*g=c*t) :
    b^2*k*g+c*t=(b*j+c)^2*f := by omega

theorem gap_scale (p q n m d : Int) (hp : p=m-d) (hq : q=m+d) (hn : n=p*q) :
    (p+q)^2-4*n = (q-p)^2 ∧ (p+q)^2-4*n = 4*d^2 := by grind

/-- Exact first-center cutoff, with an explicit certificate of the floor square root. -/
theorem first_center_iff {N s m d : Nat} (lo : s*s<N) (hi : N<(s+1)*(s+1))
    (level : m*m=N+d*d) : m=s+1 ↔ d*d≤2*s := by
  constructor
  · intro e
    subst m
    grind
  · intro e
    by_cases h : m≤s
    · have hm := Nat.mul_le_mul h h
      omega
    · by_cases h' : s+2≤m
      · have hm := Nat.mul_le_mul h' h'
        grind
      · omega

/-- Coefficient identity for (sqrt(q)-sqrt(p)) squared when the witnesses exist. -/
theorem gap_roots (x y m : Int) (sum : 2*m=x^2+y^2) :
    2*(m-x*y)=(x-y)^2 := by grind

/-- All Fermat probe budgets, in the (half-gap, smaller-factor) plane. -/
theorem probe_budget {N p d s H : Nat} (_hp : 0<p) (_hd : 0<d)
    (lo : s*s<N) (hi : N<(s+1)*(s+1)) (prod : N=p*(p+2*d)) :
    p+d-s≤H ↔ d<H ∨ (d-H)^2<2*H*p := by
  have ps : p≤s := by
    by_cases bad : s+1≤p
    · have hu := Nat.mul_le_mul bad bad
      have hv := Nat.mul_le_mul_left p (show p≤p+2*d by omega)
      omega
    · omega
  by_cases small : d<H
  · omega
  · let v := d-H
    have hv : H+v=d := by dsimp [v]; omega
    have e : (p+v)*(p+v)+2*H*p = N+v^2 := by rw [prod,← hv]; grind
    have cut : p+v≤s ↔ (p+v)*(p+v)<N := by
      constructor
      · intro h
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul h h) lo
      · intro h
        by_cases b : s+1≤p+v
        · have hb := Nat.mul_le_mul b b
          omega
        · omega
    change p+d-s≤H ↔ d<H ∨ v^2<2*H*p
    omega

/-- Iterate the square-form sign change for any finite number of ordinary moves. -/
theorem alternating_form (value : Nat → Int) (t : Int) (start : value 0 = -t)
    (turn : ∀ i, value (i+1) = -value i) (i : Nat) :
    value i=(-1 : Int)^(i+1)*t := by
  induction i with
  | zero => simp [start, Int.pow_succ]
  | succ i ih =>
    rw [turn,ih]
    rw [Int.pow_succ (-1) (i+1)]
    grind

/-- The percentage error is 100 times the signed ratio error after clearing
the positive denominator q*y² of the productive terminal state. -/
theorem percent_error (p q L y c t sign : Int)
    (terminal : p*L^2-q*y^2=sign*c*t) :
    100*(p*L^2-q*y^2)=100*sign*c*t := by rw [terminal]; grind

end RSA.ToothIdentities
