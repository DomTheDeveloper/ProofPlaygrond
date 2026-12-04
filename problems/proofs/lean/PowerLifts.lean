import Unbounded

/-! # Two simultaneous lifts of a proper-factor orbit
Sequence by Kevin L. Schwartz and Christian N. K. Anderson.
Proof and formalization by Dom the Developer.
-/
namespace A362684PowerLifts
open A362684Lifetimes Finset

def B (x : ℕ) : ℤ := ((2*x).divisors.sum id : ℕ)
def A (x : ℕ) : ℤ := 4*(x:ℤ)-B x
def quad {R : Type*} [CommRing R] (a b t : R) : R := a*t^2-b*t+1-b

theorem square_step {x p n : ℕ} (hx : 0 < x) (hp : p.Prime)
    (hc : (2*x).Coprime p) (hn : 0 < n) :
    step (x*p^2) = n ↔ quad (A x) (B x) (p:ℤ) = n := by
  have nz : x*p^2 ≠ 0 := mul_ne_zero hx.ne' (pow_ne_zero _ hp.ne_zero)
  have ds : (2*(x*p^2)).divisors.sum id =
      (2*x).divisors.sum id * (1+p+p^2) := by
    rw [← mul_assoc]
    change (∑ i ∈ (2*x*p^2).divisors, i) = _ * _
    rw [(hc.pow_right 2).sum_divisors_mul, ← ArithmeticFunction.sigma_one_apply (p^2),
      ArithmeticFunction.sigma_one_apply_prime_pow hp]
    simp [sum_range_succ]
  simp only [step, nz, ↓reduceIte, ds]
  have alg : quad (A x) (B x) (p:ℤ) =
      (4*(x*p^2)+1 : ℕ) - ((2*x).divisors.sum id * (1+p+p^2) : ℕ) := by
    unfold quad A B
    push_cast
    ring
  rw [alg]
  omega

theorem divisor_sum_gt_one {x : ℕ} (h : 0 < x) : 1 < B x := by
  have hmem : 2*x ∈ (2*x).divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by positivity⟩
  have hh := Finset.single_le_sum (f := (id : ℕ → ℕ)) (fun _ _ => Nat.zero_le _) hmem
  unfold B
  change 2*x ≤ (2*x).divisors.sum id at hh
  omega

theorem quad_pos_leading {a b t : ℤ} (hb : 1 < b) (ht : 0 < t)
    (h : 0 < quad a b t) : 0 < a := by
  by_contra! ha
  have h1 := mul_nonpos_of_nonpos_of_nonneg ha (sq_nonneg t)
  have h2 := mul_pos (show 0 < b by omega) ht
  unfold quad at h
  omega

def H (x y : ℕ) : ℤ := 4*A x*y
def K (x : ℕ) : ℤ := (B x)^2+4*A x*(B x-1)

theorem square_lift {x y z p q r : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hp : p.Prime) (hq : q.Prime) (hr : 0 < r)
    (cp : (2*x).Coprime p) (cq : (2*y).Coprime q)
    (first : step (x*p^2) = y*q^2) (second : step (y*q^2) = z*r^2) :
    ((z:ℤ)*r*(2*A x*p-B x))^2 =
      z*(H x y*(q:ℤ)^2+K x)*quad (A y) (B y) (q:ℤ) := by
  have eq1 := (square_step hx hp cp (show 0 < y*q^2 from Nat.mul_pos hy (pow_pos hq.pos _))).mp first
  have eq2 := (square_step hy hq cq (show 0 < z*r^2 by positivity)).mp second
  push_cast at eq1 eq2
  unfold quad at eq1
  have comp : (2*A x*p-B x)^2 = H x y*(q:ℤ)^2+K x := by
    unfold H K
    linear_combination 4*A x*eq1
  rw [eq2, ← comp]
  ring

/-- Positive coefficients give a quartic with no repeated complex root.
The second expression is the formal derivative at t. -/
theorem quartic_nonsingular {h c d e : ℤ} (hh : 0 < h) (hc : 0 < c)
    (hd : 0 < d) (he : 1 < e) (t : ℂ) :
    let f := (h:ℂ)*t^2+c
    let g := quad (d:ℂ) (e:ℂ) t
    ¬(f*g = 0 ∧ 2*h*t*g+f*(2*d*t-e) = 0) := by
  dsimp
  unfold quad
  rintro ⟨zeroProd, dz⟩
  have hne : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have cne : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have disjoint (hf : (h:ℂ)*t^2+c=0) (hg : (d:ℂ)*t^2-e*t+1-e=0) : False := by
    have lin : (h:ℂ)*e*t = -(d*c+h*(e-1)) := by linear_combination d*hf - h*hg
    have eqn : ((d:ℂ)*c+h*(e-1))^2+h*c*e^2 = 0 := by
      linear_combination h*e^2*hf - (h*e*t-(d*c+h*(e-1)))*lin
    have eqi : (d*c+h*(e-1))^2+h*c*e^2 = 0 := by exact_mod_cast eqn
    have pos : 0 < (d*c+h*(e-1))^2+h*c*e^2 := by
      have : 0 < e := by omega
      positivity
    omega
  rcases mul_eq_zero.mp zeroProd with hf|hg
  · rw [hf,zero_mul,add_zero] at dz
    rcases mul_eq_zero.mp dz with left|right
    · have ht : t=0 := (mul_eq_zero.mp left).resolve_left (mul_ne_zero (by norm_num) hne)
      simp [ht,cne] at hf
    · exact disjoint hf right
  · rw [hg,mul_zero,zero_add] at dz
    rcases mul_eq_zero.mp dz with left|right
    · exact disjoint left hg
    · have disc : (e:ℂ)^2+4*d*(e-1) = 0 := by
        linear_combination (2*d*t-e)*right - 4*d*hg
      have di : e^2+4*d*(e-1)=0 := by exact_mod_cast disc
      have : 0 < e-1 := by omega
      have : 0 < e^2+4*d*(e-1) := by positivity
      omega

#print axioms divisor_sum_gt_one
#print axioms quad_pos_leading
#print axioms square_step
#print axioms square_lift
#print axioms quartic_nonsingular
end A362684PowerLifts
