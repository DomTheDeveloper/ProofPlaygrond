import RSA.ToothMidpoint
import Std

namespace RSA.ToothLayers
open RSA.ToothMidpoint

theorem cancel_unit (D M a s t : Int) (hd : M ∣ D*a) (h : a*s = 1+M*t) :
    M ∣ D := by
  obtain ⟨b,hb⟩ := hd
  refine ⟨b*s-D*t,?_⟩
  have h₁ := congrArg (fun v : Int => v*s) hb
  have h₂ := congrArg (fun v : Int => v*D) h
  grind

/-- Within the simple-root class, two preimages with equal square and
invertible sum agree. The inverse is supplied for exactly the precision used. -/
theorem unique_in_ball (M x y s t : Int) (eq : M ∣ x*x-y*y)
    (unit : (x+y)*s=1+M*t) : M ∣ x-y := by
  apply cancel_unit (x-y) M (x+y) s t _ unit
  have h : (x-y)*(x+y)=x*x-y*y := by grind
  rw [h]; exact eq

/-- Every target value N+r*t is attained modulo arbitrary powers in a simple
root class. This is the existence half of the simple-root fiber argument. -/
theorem prescribed_target (N r x s t : Int) (root : r ∣ x*x-N)
    (unit : r ∣ 2*x*s-1) : squareAtAllPowers (N+r*t) r := by
  obtain ⟨c,hc⟩ := root
  apply unit_certificate (y:=x) (s:=s) _ unit
  exact ⟨c-t,by grind⟩

theorem project_pairs (r chi units singles : Int)
    (h : r-1=2*units+singles) (hz : singles=1+chi) :
    2*units=r-2-chi ∧ 2*(units+singles)=r+chi := by omega

/-- Numerator of all retained singular layers at common modulus r^(2K+2). -/
def singular : Nat → Int → Int
  | 0, _ => 0
  | k+1,r => r^2*singular k r+r*(r-1)

theorem singular_sum (K : Nat) (r : Int) :
    (r+1)*singular K r = r*((r^2)^K-1) := by
  induction K with
  | zero => simp [singular]
  | succ k ih =>
    have h := congrArg (fun z : Int => r^2*z) ih
    simp only [singular,Int.pow_succ]
    grind

/-- Summing the endpoint budgets of disjoint progressions preserves coverage. -/
theorem sum_bounds (rows : List (Nat × Nat × Nat))
    (h : ∀ t ∈ rows, t.1≤t.2.1 ∧ t.2.1≤t.2.2) :
    (rows.map Prod.fst).sum ≤ (rows.map (fun t => t.2.1)).sum ∧
    (rows.map (fun t => t.2.1)).sum ≤ (rows.map (fun t => t.2.2)).sum := by
  induction rows with
  | nil => simp
  | cons t ts ih =>
    have h₀ := h t (by simp)
    have h₁ := ih (fun u hu => h u (by simp [hu]))
    simp only [List.map_cons,List.sum_cons]
    omega

/-- CRT existence, given a Bézout identity for coprime moduli. -/
theorem crt_pair (M R u v a b : Int) (cop : M*u+R*v=1) :
    ∃ x : Int, M ∣ x-a ∧ R ∣ x-b := by
  refine ⟨a*R*v+b*M*u, ⟨(b-a)*u,?_⟩, ⟨(a-b)*v,?_⟩⟩
  · have h := congrArg (fun t : Int => t*a) cop
    grind
  · have h := congrArg (fun t : Int => t*b) cop
    grind

/-- CRT uniqueness of the simultaneous class modulo the product. -/
theorem crt_unique (M R u v d : Int) (cop : M*u+R*v=1)
    (hm : M ∣ d) (hr : R ∣ d) : M*R ∣ d := by
  obtain ⟨c,hc⟩ := hm
  obtain ⟨e,he⟩ := hr
  refine ⟨e*u+c*v,?_⟩
  calc
    d = d*(M*u+R*v) := by rw [cop,Int.mul_one]
    _ = (M*u)*d + (R*v)*d := by grind
    _ = (M*u)*(R*e) + (R*v)*d := congrArg (fun t => (M*u)*t+(R*v)*d) he
    _ = (M*u)*(R*e) + (R*v)*(M*c) := congrArg (fun t => (M*u)*(R*e)+(R*v)*t) hc
    _ = M*R*(e*u+c*v) := by grind

/-- This is the actual square-root conjugate algebra even for nonsquare N:
(a,b) denotes a+b√N. There is no hypothesis asserting a rational sqrt(N). -/
def quadMul (N : Int) (u v : Int × Int) :=
  (u.1*v.1+N*u.2*v.2, u.1*v.2+u.2*v.1)

theorem conjugate_offset (m d N : Int) (h : m^2=N+d^2) :
    quadMul N (m,-1) (m,1) = (d^2,0) := by
  apply Prod.ext <;> simp [quadMul] <;> grind

end RSA.ToothLayers
