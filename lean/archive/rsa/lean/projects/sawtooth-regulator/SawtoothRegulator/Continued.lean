module

public import SawtoothRegulator.Descent
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace SawtoothRegulator

def nextPQ (N s P Q : ℤ) : ℤ × ℤ :=
  let t := ((s+P)/Q)*Q-P
  (t,(N-t^2)/Q)

def nextConvergent (a H H₀ K K₀ : ℤ) : ℤ × ℤ := (a*H+H₀,a*K+K₀)

theorem convergent_determinant (a H H₀ K K₀ : ℤ) :
    (nextConvergent a H H₀ K K₀).1*K-H*(nextConvergent a H H₀ K K₀).2 =
    -(H*K₀-H₀*K) := by unfold nextConvergent; ring

theorem next_norm {N P Q Q' t : ℤ} (h : N-(t*Q-P)^2=Q*Q') :
    (t*Q-P)^2-N= -Q*Q' := by linarith

theorem prime_convergent_iff {r H N m K Q : ℕ} (prime : r.Prime) (den : r∣N)
    (h : H^2=m*N*K^2+Q ∨ H^2+Q=m*N*K^2) : r∣H ↔ r∣Q := by
  have d : r∣m*N*K^2 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right den _) _
  have hs : r∣H^2 ↔ r∣H := ⟨prime.dvd_of_dvd_pow, fun z => dvd_pow z (by decide)⟩
  rcases h with h|h
  · rw [← hs,h]; exact (Nat.dvd_add_iff_right d).symm
  · rw [← hs]; have both : r∣H^2+Q := h ▸ d
    exact ⟨fun dx => (Nat.dvd_add_iff_right dx).mpr both,
      fun dq => (Nat.dvd_add_iff_left dq).mpr both⟩

theorem norm_witness {g h v a s : ℤ} (w : g*v^2-h*a^2=s) :
    (g*v)^2-(g*h)*a^2=g*s := by linear_combination g*w

theorem approximation_identity {g h v a s ξ : ℝ} (w : g*v^2-h*a^2=s)
    (root : ξ^2=g*h) (ha : a≠0) (hg : g≠0) :
    (a^2*(g*v/a-ξ))*(v/a+ξ/g)=s := by
  field_simp
  linear_combination g*w-a^2*root

theorem farey_parent {g h v a s : ℤ} (w : g*v^2-h*a^2=s) :
    (g*v)*(v-a)-a*(h*a-g*v)=s := by linear_combination w

theorem mediant_distance {b a u c : ℚ} (ha : a≠0) (hac : a+c≠0) :
    b/a-(b+u)/(a+c)=(b*c-a*u)/(a*(a+c)) := by field_simp; ring

theorem pell_coordinates (b a d : ℤ) :
    (b^2+d*a^2)^2-d*(2*a*b)^2=(b^2-d*a^2)^2 := by ring

theorem cayley_inverse {R : Type*} [Field R] {d t : R} (den : 1-d*t^2 ≠ 0) :
    ((1+d*t^2)/(1-d*t^2))^2-d*(2*t/(1-d*t^2))^2=1 := by field_simp; ring

theorem cayley_parameter {R : Type*} [Field R] {x y d : R} (norm : x^2-d*y^2=1)
    (pos : x+1 ≠ 0) :
    (1-d*(y/(x+1))^2)*(x+1)^2=2*(x+1) := by
  field_simp; linear_combination norm

theorem pencil_norm {A B C d : ℤ} (h : B^2-A*C=d) (k : ℤ) :
    (B+C*k)^2-d=C*(A+2*B*k+C*k^2) := by linear_combination h

theorem pencil_band {W d C : ℝ} (h : |W^2-d|≤2 * |C| * |W|) :
    (|W|-|C|)^2 ≤ d+C^2 ∧ d+C^2 ≤ (|W|+|C|)^2 := by
  rw [abs_le] at h
  constructor <;> nlinarith [sq_abs W,sq_abs C]

theorem witness_residue {g h v a s : ℤ} (w : g*v^2-h*a^2=s) :
    g*v^2 ≡ s [ZMOD a^2] := Int.modEq_iff_dvd.mpr ⟨-h,by linear_combination -w⟩

theorem ramified_sign {n e y : ℤ} (w : e∣2*y) (d : n∣e) : n∣2*y := d.trans w

end SawtoothRegulator
