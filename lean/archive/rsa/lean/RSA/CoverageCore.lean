import Std

/-!
# Coverage of the Harvey–Hittmeir row windows

Integer formulation of the interval, stationary lattice, and common progression
in `code/atlas-maps/hh_coverage.py` (Harvey–Hittmeir, Algorithm 4.3,
https://arxiv.org/abs/2105.11105). Here `t` denotes the code’s `m0`.
`full_family_coverage` handles every reduced basis in the matching cell.
`full_family_recovery` specializes to the deterministic generator and exact
radius. Both results concern the full family of rows.
All floor divisions below are Euclidean, including for signed row coefficients.
-/

namespace RSA.CoverageCore

theorem weighted_discriminant (N a b p q : Int) (hN : N = p * q) :
    (a * q + b * p) ^ 2 - 4 * (a * b * N) = (a * q - b * p) ^ 2 := by
  subst N
  grind

theorem weighted_factorisation (N a b p q X : Int) (hN : N = p * q) :
    (X - a * q) * (X - b * p) = X ^ 2 - (a * q + b * p) * X + a * b * N := by
  subst N
  grind

theorem axis_witness (N b p q : Int) (_hN : N = p * q) :
    (0 : Int) * q + b * p = b * p := by simp

/-- Integer square comparison, also allowing a signed left argument. -/
private theorem le_of_sq {x y : Int} (hy : 0 ≤ y) (h : x^2 ≤ y^2) : x ≤ y := by
  apply Classical.byContradiction
  intro hn
  have := Int.mul_pos (show 0 < x-y by omega) (show 0 < x+y by omega)
  grind

/-- Consecutive interval starts are s + ceil(s/t). -/
def nextStart (t s : Int) := s + (s + t - 1) / t

inductive Start (t : Int) : Int → Prop
  | first : Start t 1
  | next {s} : Start t s → Start t (nextStart t s)

private theorem findCell (t p s : Int) (ht : 0 < t) (hs : 0 < s)
    (hsp : s ≤ p) (start : Start t s) :
    ∃ z, Start t z ∧ 0 < z ∧ z ≤ p ∧ p < nextStart t z := by
  have inc : s < nextStart t s := by
    have := (Int.le_ediv_iff_mul_le ht (a := 1) (b := s+t-1)).2 (by omega)
    unfold nextStart
    omega
  by_cases h : p < nextStart t s
  · exact ⟨s, start, hs, hsp, h⟩
  · exact findCell t p (nextStart t s) ht (by omega) (by omega) (.next start)
termination_by (p - s).toNat
decreasing_by omega

/-- The geometric cell bound with its ceiling removed exactly. -/
theorem cell_width {s t p : Int} (ht : 0 < t) (hp : p < nextStart t s) :
    (p-s)*t < s := by
  unfold nextStart at hp
  have h := (Int.le_ediv_iff_mul_le ht (a := p-s+1) (b := s+t-1)).1 (by omega)
  grind

/-- A vector in the stationary lattice is parametrised by the free integers
(a,k), with b = a·gamma + k·m. -/
structure Vec where
  a : Int
  k : Int

def Vec.b (u : Vec) (m gamma : Int) := u.a*gamma + u.k*m
def Vec.x (u : Vec) (N : Int) := N*u.a
def Vec.y (u : Vec) (N t s m gamma : Int) := t*(s^2*u.b m gamma - u.x N)

private def norm (x y : Int) := x^2 + y^2
private def dot (x y z w : Int) := x*z + y*w

structure Reduced (N t s m gamma : Int) (u v : Vec) : Prop where
  unimodular : (u.a*v.k - u.k*v.a)^2 = 1
  ordered : norm (u.x N) (u.y N t s m gamma) ≤ norm (v.x N) (v.y N t s m gamma)
  lower : -norm (u.x N) (u.y N t s m gamma) ≤
    2*dot (u.x N) (u.y N t s m gamma) (v.x N) (v.y N t s m gamma)
  upper : 2*dot (u.x N) (u.y N t s m gamma) (v.x N) (v.y N t s m gamma) ≤
    norm (u.x N) (u.y N t s m gamma)

/-- The nearest-integer quotient strictly shortens the second vector whenever
the Gauss stopping test fails. Half-integer ties round toward positive infinity. -/
private theorem shear_decreases (A C : Int) (hA : 0 < A)
    (outside : ¬ (-A ≤ 2*C ∧ 2*C ≤ A)) :
    let k := (2*C+A)/(2*A)
    k*(k*A-2*C) < 0 := by
  let k := (2*C+A)/(2*A)
  have den : 0 < 2*A := by omega
  have lo : k*(2*A) ≤ 2*C+A := (Int.le_ediv_iff_mul_le den).mp (Int.le_refl _)
  have hi : 2*C+A < (k+1)*(2*A) := (Int.ediv_lt_iff_lt_mul den).mp (by change k < k+1; omega)
  change k*(k*A-2*C) < 0
  by_cases pos : 0 < k
  · have gap : k*A < 2*C := by
      by_cases one : k = 1
      · rw [one] at lo ⊢; grind
      · have := Int.mul_pos (show 0 < k-1 by omega) hA
        grind
    have := Int.mul_pos pos (show 0 < 2*C-k*A by omega)
    grind
  · have neg : k < 0 := by
      apply Classical.byContradiction
      intro no
      have eq : k = 0 := by omega
      rw [eq] at lo hi
      grind
    have h := Int.mul_nonneg (show 0 ≤ -k-1 by omega) (Int.le_of_lt hA)
    have gap : 2*C < k*A := by grind
    have := Int.mul_pos (show 0 < -k by omega) (show 0 < k*A-2*C by omega)
    grind

/-- Exact Gauss loop on the ordered basis. Its termination measure is the
sum of squared lengths. The certificate travels with the returned pair. -/
private def reduceOrdered (N t s m gamma : Int) (u v : Vec)
    (hd : (u.a*v.k-u.k*v.a)^2 = 1)
    (ho : norm (u.x N) (u.y N t s m gamma) ≤ norm (v.x N) (v.y N t s m gamma)) :
    {uv : Vec × Vec // Reduced N t s m gamma uv.1 uv.2} := by
  let x := u.x N
  let y := u.y N t s m gamma
  let z := v.x N
  let w := v.y N t s m gamma
  by_cases h : -norm x y ≤ 2*dot x y z w ∧ 2*dot x y z w ≤ norm x y
  · exact ⟨(u,v),hd,ho,h.1,h.2⟩
  · have ha : 0 < norm x y := by
      have xx := Int.sq_nonneg x
      have yy := Int.sq_nonneg y
      apply Classical.byContradiction
      intro hn
      have x0 : x = 0 := by
        have hsq : x^2 = 0 := by unfold norm at hn; omega
        have := Int.mul_eq_zero.mp (show x*x = 0 by grind only)
        omega
      have y0 : y = 0 := by
        have hsq : y^2 = 0 := by unfold norm at hn; omega
        have := Int.mul_eq_zero.mp (show y*y = 0 by grind only)
        omega
      simp [x0,y0,norm,dot] at h
    let e : Int := -((2*dot x y z w + norm x y)/(2*norm x y))
    let v' : Vec := ⟨v.a+e*u.a,v.k+e*u.k⟩
    have hx : v'.x N = z+e*x := by dsimp [v', x, z, Vec.x]; grind
    have hy : v'.y N t s m gamma = w+e*y := by
      dsimp [v', y, w, Vec.x, Vec.y, Vec.b]; grind
    have hd' : (u.a*v'.k-u.k*v'.a)^2 = 1 := by
      have hdet : u.a*v'.k-u.k*v'.a = u.a*v.k-u.k*v.a := by dsimp [v']; grind
      rw [hdet, hd]
    have dec : norm (v'.x N) (v'.y N t s m gamma) < norm z w := by
      rw [hx, hy]
      have short := shear_decreases (norm x y) (dot x y z w) ha h
      have delta : norm (z+e*x) (w+e*y) - norm z w =
          (-e)*((-e)*norm x y-2*dot x y z w) := by simp only [norm,dot]; grind
      simp only [e,Int.neg_neg] at delta
      dsimp only at short
      dsimp only [e]
      omega
    have nonneg : 0 ≤ norm (v'.x N) (v'.y N t s m gamma) := by
      exact Int.add_nonneg (Int.sq_nonneg _) (Int.sq_nonneg _)
    have unonneg : 0 ≤ norm (u.x N) (u.y N t s m gamma) :=
      Int.add_nonneg (Int.sq_nonneg _) (Int.sq_nonneg _)
    change norm (v'.x N) (v'.y N t s m gamma) < norm (v.x N) (v.y N t s m gamma) at dec
    by_cases ord : norm (u.x N) (u.y N t s m gamma) ≤ norm (v'.x N) (v'.y N t s m gamma)
    · exact reduceOrdered N t s m gamma u v' hd' ord
    · have swap : (v'.a*u.k-v'.k*u.a)^2 = (u.a*v'.k-u.k*v'.a)^2 := by grind
      exact reduceOrdered N t s m gamma v' u (swap.trans hd') (by omega)
termination_by (norm (u.x N) (u.y N t s m gamma) + norm (v.x N) (v.y N t s m gamma)).toNat
decreasing_by all_goals simp +zetaDelta only at * <;> omega

private def unsignedBasis (N t s m gamma : Int) :
    {uv : Vec × Vec // Reduced N t s m gamma uv.1 uv.2} := by
  let u : Vec := ⟨1,0⟩
  let v : Vec := ⟨0,1⟩
  by_cases h : norm (u.x N) (u.y N t s m gamma) ≤ norm (v.x N) (v.y N t s m gamma)
  · exact reduceOrdered N t s m gamma u v (by decide) h
  · exact reduceOrdered N t s m gamma v u (by decide) (by omega)

/-- The public generator's sign convention makes the first nonzero transformed
coordinate positive. Swapping on strict inequality preserves its length ties. -/
def basis (N t s m gamma : Int) : {uv : Vec × Vec // Reduced N t s m gamma uv.1 uv.2} := by
  let row := unsignedBasis N t s m gamma
  let u := row.val.1
  let v := row.val.2
  have red : Reduced N t s m gamma u v := row.property
  by_cases flip : u.x N < 0 ∨ (u.x N = 0 ∧ u.y N t s m gamma < 0)
  · let u' : Vec := ⟨-u.a,-u.k⟩
    have hx : u'.x N = -u.x N := by dsimp [u',Vec.x]; grind
    have hy : u'.y N t s m gamma = -u.y N t s m gamma := by
      dsimp [u',Vec.x,Vec.y,Vec.b]; grind
    have length : norm (u'.x N) (u'.y N t s m gamma) = norm (u.x N) (u.y N t s m gamma) := by
      rw [hx,hy]; simp only [norm]; grind
    have prod : dot (u'.x N) (u'.y N t s m gamma) (v.x N) (v.y N t s m gamma) =
        -dot (u.x N) (u.y N t s m gamma) (v.x N) (v.y N t s m gamma) := by
      rw [hx,hy]; simp only [dot]; grind
    refine ⟨(u',v),?_,?_,?_,?_⟩
    · have eq : u'.a*v.k-u'.k*v.a = -(u.a*v.k-u.k*v.a) := by dsimp [u']; grind
      rw [eq]; have := red.unimodular; grind
    · rw [length]; exact red.ordered
    · rw [length,prod]; have := red.upper; omega
    · rw [length,prod]; have := red.lower; omega
  · exact row

theorem reduced_exists (N t s m gamma : Int) : ∃ u v, Reduced N t s m gamma u v :=
  let row := basis N t s m gamma
  ⟨row.val.1,row.val.2,row.property⟩

/-- The reduced-basis conditions bound the squared length in terms of the
absolute determinant. The identity used here is the two-dimensional Gram identity. -/
private theorem short_norm (x y z w D : Int) (hD : 0 ≤ D)
    (det : (x*w-y*z)^2 = D^2) (ord : norm x y ≤ norm z w)
    (lo : -norm x y ≤ 2*dot x y z w) (hi : 2*dot x y z w ≤ norm x y) :
    norm x y ≤ 2*D := by
  let A := norm x y
  let B := norm z w
  let C := dot x y z w
  have hA : 0 ≤ A := Int.add_nonneg (Int.sq_nonneg _) (Int.sq_nonneg _)
  have h1 := Int.mul_nonneg (show 0 ≤ A-2*C by omega) (show 0 ≤ A+2*C by omega)
  have h2 := Int.mul_nonneg hA (show 0 ≤ B-A by omega)
  have gram : A*B-C^2 = (x*w-y*z)^2 := by dsimp [A,B,C,norm,dot]; grind
  exact le_of_sq (by omega) (by have := Int.sq_nonneg A; grind)

/-- Twice each signed coordinate fits the integer envelope K. -/
private theorem coord_bound (x y D K : Int) (hK : 0 ≤ K)
    (h : norm x y ≤ 2*D) (cap : 16*D ≤ K^2) :
    -K ≤ 2*x ∧ 2*x ≤ K ∧ -K ≤ 2*y ∧ 2*y ≤ K := by
  unfold norm at h
  have hx := Int.sq_nonneg x
  have hy := Int.sq_nonneg y
  have h1 := le_of_sq (x := -2*x) hK (by grind)
  have h2 := le_of_sq (x := 2*x) hK (by grind)
  have h3 := le_of_sq (x := -2*y) hK (by grind)
  have h4 := le_of_sq (x := 2*y) hK (by grind)
  grind

/-- Bound the linear plus quadratic displacement after clearing all denominators.
Here d = t·(p−s), so 0 ≤ d ≤ s ≤ p. -/
private theorem displacement (d s p X Y K : Int) (hd : 0 ≤ d) (hds : d ≤ s)
    (hsp : s ≤ p) (hK : 0 ≤ K) (hx : 2*X ≤ K) (hy : 2*Y ≤ K) :
    d*(p*Y + d*X) ≤ s*p*K := by
  have h1 := Int.mul_le_mul_of_nonneg_left hx hd
  have h2 := Int.mul_le_mul_of_nonneg_left hy (show 0 ≤ p by omega)
  have h3 := Int.mul_le_mul_of_nonneg_right (show d ≤ p by omega) hK
  have h4 : 2*(p*Y+d*X) ≤ 2*(p*K) := by grind
  have h5 := Int.mul_le_mul_of_nonneg_left h4 hd
  have h6 := Int.mul_le_mul_of_nonneg_right hds (Int.mul_nonneg (show 0 ≤ p by omega) hK)
  grind

private theorem center_bound {N t s m gamma L p q : Int} {u v : Vec}
    (hN : N = p*q) (hp : 0 < p) (hNpos : 0 < N) (ht : 0 < t) (hm : 0 < m)
    (hs : 0 < s) (hsp : s ≤ p) (hend : p < nextStart t s)
    (hL : 0 ≤ L) (hcap : 16*N ≤ L^2*(m*t)^3) (red : Reduced N t s m gamma u v) :
    let U := u.a*q + u.b m gamma*p
    let C := u.a*N + u.b m gamma*s^2;
    -(s*(L*m^2)) ≤ s*U-C ∧ s*U-C ≤ s*(L*m^2) := by
  let X := u.x N
  let Y := u.y N t s m gamma
  let Z := v.x N
  let W := v.y N t s m gamma
  let D := N*m*t*s^2
  let K := s*(L*m^2)*t^2
  have det : X*W-Y*Z = D*(u.a*v.k-u.k*v.a) := by
    dsimp [X,Y,Z,W,D,Vec.x,Vec.y,Vec.b]; grind
  have det2 : (X*W-Y*Z)^2 = D^2 := by
    rw [det, Int.mul_pow, red.unimodular, Int.mul_one]
  have hD : 0 ≤ D := Int.mul_nonneg
    (Int.le_of_lt (Int.mul_pos (Int.mul_pos hNpos hm) ht)) (Int.sq_nonneg _)
  have hK : 0 ≤ K := Int.mul_nonneg
    (Int.mul_nonneg (by omega) (Int.mul_nonneg hL (Int.sq_nonneg _))) (Int.sq_nonneg _)
  have short := short_norm X Y Z W D hD det2 red.ordered red.lower red.upper
  have scale := Int.mul_le_mul_of_nonneg_right hcap
    (Int.mul_nonneg (Int.le_of_lt (Int.mul_pos hm ht)) (Int.sq_nonneg s))
  have cap : 16*D ≤ K^2 := by dsimp [D,K]; grind
  obtain ⟨hx0,hx1,hy0,hy1⟩ := coord_bound X Y D K hK short cap
  let d := (p-s)*t
  have hd : 0 ≤ d := Int.mul_nonneg (by omega) (by omega)
  have hds : d ≤ s := Int.le_of_lt (cell_width ht hend)
  have upper := displacement d s p X Y K hd hds hsp hK hx1 hy1
  have lower := displacement d s p (-X) (-Y) K hd hds hsp hK (by grind) (by grind)
  let E := s*(u.a*q+u.b m gamma*p) - (u.a*N+u.b m gamma*s^2)
  let M := p*s*t^2
  have id : M*E = d*(p*Y+d*X) := by dsimp [M,E,d,Y,X,Vec.y,Vec.x]; rw [hN]; grind
  have rhs : M*(s*(L*m^2)) = s*p*K := by dsimp [M,K]; grind
  have hM : 0 < M := Int.mul_pos (Int.mul_pos hp hs) (by have := Int.mul_pos ht ht; grind)
  change -(s*(L*m^2)) ≤ E ∧ E ≤ s*(L*m^2)
  constructor <;> apply (Int.mul_le_mul_left hM).mp <;> grind

/-- Row offset j, including the floor of the (possibly negative) center. -/
def offset (C s step L tau : Int) := step*(C/(s*step)-L) + tau

private theorem window_index {U C s step L tau : Int} (hs : 0 < s) (hstep : 0 < step)
    (bounds : -(s*(L*step)) ≤ s*U-C ∧ s*U-C ≤ s*(L*step)) (res : U % step = tau) :
    ∃ i : Int, 0 ≤ i ∧ i ≤ 2*L ∧ U = offset C s step L tau + step*i := by
  let k := C/(s*step)
  let h := U/step
  have flo : k*(s*step) ≤ C := (Int.le_ediv_iff_mul_le (Int.mul_pos hs hstep)).mp (Int.le_refl _)
  have fhi : C < (k+1)*(s*step) :=
    (Int.ediv_lt_iff_lt_mul (Int.mul_pos hs hstep)).mp (by change k < k+1; omega)
  have lo : k-L ≤ h := (Int.le_ediv_iff_mul_le hstep).mpr <|
    (Int.mul_le_mul_left hs).mp (by grind)
  have hi : h < k+L+1 := (Int.ediv_lt_iff_lt_mul hstep).mpr <|
    (Int.mul_lt_mul_left hs).mp (by grind)
  refine ⟨h-k+L, by omega, by omega, ?_⟩
  have splitU := Int.mul_ediv_add_emod U step
  rw [res] at splitU
  change U = step*(k-L)+tau+step*(h-k+L)
  change step*h+tau = U at splitU
  grind

/-- Extended Euclid on public natural inputs, with its Bézout certificate. -/
private def bezout (a b : Nat) :
    {c : Int × Int // c.1*(a : Int) + c.2*(b : Int) = (a.gcd b : Int)} := by
  by_cases ha : a = 0
  · subst a
    exact ⟨(0,1), by simp⟩
  · obtain ⟨⟨x,y⟩,eq⟩ := bezout (b%a) a
    refine ⟨(y-x*(b/a : Nat),x), ?_⟩
    rw [Nat.gcd_rec a b]
    have splitNat := Nat.div_add_mod b a
    have splitInt : (a : Int)*(↑(b/a) : Int) + (↑(b%a) : Int) = b := by
      exact_mod_cast splitNat
    change x*(↑(b%a) : Int) + y*(a : Int) = _ at eq
    change (y-x*(↑(b/a) : Int))*(a : Int) + x*(b : Int) = _
    rw [← eq, ← splitInt]
    grind
termination_by a
decreasing_by exact Nat.mod_lt _ (by omega)

/-- A public inverse of sigma modulo m². One Newton lift squares the error. -/
def inverse (sigma m : Int) : Int :=
  let c := (bezout sigma.natAbs m.natAbs).val.1
  c*(2-c*sigma)

private theorem lift_inverse (x y sigma m : Int) (cert : x*sigma+y*m = 1) :
    m^2 ∣ sigma*(x*(2-x*sigma))-1 := by
  refine ⟨-y^2, ?_⟩
  have err : sigma*x-1 = -(y*m) := by grind
  calc
    _ = -(sigma*x-1)^2 := by grind
    _ = _ := by rw [err]; grind

private theorem inverse_spec {sigma m : Int} (hs : 0 < sigma) (hm : 0 < m)
    (unit : sigma.gcd m = 1) : m^2 ∣ sigma*inverse sigma m-1 := by
  let e := bezout sigma.natAbs m.natAbs
  apply lift_inverse e.val.1 e.val.2
  calc
    _ = e.val.1*(sigma.natAbs : Int) + e.val.2*(m.natAbs : Int) :=
      (congrArg (fun z : Int => e.val.1*z+e.val.2*m)
        (show sigma = (sigma.natAbs : Int) by omega)).trans
        (congrArg (fun z : Int => e.val.1*(sigma.natAbs : Int)+e.val.2*z)
          (show m = (m.natAbs : Int) by omega))
    _ = (sigma.gcd m : Int) := e.property
    _ = 1 := by rw [unit]; rfl

def gamma (N m sigma : Int) := (N*(inverse sigma m)^2) % m
def phase (N m sigma a b : Int) := (a*N*inverse sigma m+b*sigma) % (m^2)

private theorem stationary {N m sigma p q : Int} (u : Vec) (hN : N = p*q)
    (hs : 0 < sigma) (hm : 0 < m) (unit : sigma.gcd m = 1) (cell : m ∣ p-sigma) :
    let b := u.b m (gamma N m sigma)
    (u.a*q+b*p) % (m^2) = phase N m sigma u.a b := by
  let r := inverse sigma m
  let b := u.b m (gamma N m sigma)
  obtain ⟨k,hk⟩ := cell
  obtain ⟨h,hh⟩ := inverse_spec hs hm unit
  change sigma*r-1 = m^2*h at hh
  let j := u.k-u.a*((N*r^2)/m)
  have splitN := Int.mul_ediv_add_emod (N*r^2) m
  have hb : b = u.a*N*r^2 + m*j := by
    dsimp only [b,Vec.b,gamma,j]
    change u.a*((N*r^2)%m)+u.k*m = _
    rw [show (N*r^2)%m = N*r^2-m*((N*r^2)/m) by omega]
    grind
  have hpr : p*r-1 = m*(m*h+k*r) := by
    rw [show p = sigma+m*k by omega]
    grind
  have diff : b-u.a*q*r = m*j+u.a*q*r*(p*r-1) := by rw [hb,hN]; grind
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.emod_eq_zero_of_dvd
  refine ⟨-u.a*q*h + k*(j+u.a*q*r*(m*h+k*r)), ?_⟩
  change u.a*q+b*p-(u.a*N*r+b*sigma) = _
  calc
    _ = -u.a*q*(sigma*r-1)+(p-sigma)*(b-u.a*q*r) := by rw [hN]; grind
    _ = _ := by rw [hh,hk,diff,hpr]; grind

/-- A public cell and the actual finite progression attached to its short row. -/
def rowOffset (N m s sigma L : Int) (u : Vec) :=
  let b := u.b m (gamma N m sigma)
  offset (u.a*N+b*s^2) s (m^2) L (phase N m sigma u.a b)

/-- Full-family coverage. Each factor in the processed range has a generated
interval start and a unit residue. *Every* reduced basis for this public cell
puts the true weighted sum in the common window, independently of tie choices.
The exact ceiling lambda is the least nonnegative L satisfying the stated cap. -/
theorem full_family_coverage {N m t L p q : Int}
    (hN : N = p*q) (hp : 1 < p) (hq : p < q)
    (hm : 0 < m) (ht : 0 < t) (coprime : N.gcd m = 1)
    (hL : 0 ≤ L) (cap : 16*N ≤ L^2*(m*t)^3) :
    ∃ s sigma, Start t s ∧ 0 < s ∧ s^2 < N ∧ s ≤ p ∧ p < nextStart t s ∧
      1 ≤ sigma ∧ sigma ≤ m ∧ sigma.gcd m = 1 ∧ m ∣ p-sigma ∧
      ∀ u v, Reduced N t s m (gamma N m sigma) u v →
        ∃ i : Int, 0 ≤ i ∧ i ≤ 2*L ∧
          u.a*q + u.b m (gamma N m sigma)*p = rowOffset N m s sigma L u + m^2*i := by
  obtain ⟨s,start,hs,hsp,hend⟩ := findCell t p 1 ht (by decide) (by omega) .first
  let sigma := 1+(p-1)%m
  have hr0 := Int.emod_nonneg (p-1) (by omega : m ≠ 0)
  have hr1 := Int.emod_lt_of_pos (p-1) hm
  have hsig : 0 < sigma := by dsimp [sigma]; omega
  have k := Int.mul_ediv_add_emod (p-1) m
  have cell : m ∣ p-sigma := ⟨(p-1)/m, by dsimp [sigma]; omega⟩
  let g := sigma.gcd m
  have gs := Int.gcd_dvd_left sigma m
  have gm := Int.gcd_dvd_right sigma m
  have gp : (g : Int) ∣ p := by
    obtain ⟨c,hc⟩ := cell
    rw [show p = sigma+m*c by omega]
    exact Int.dvd_add gs (Int.dvd_mul_of_dvd_left gm)
  have gN : g ∣ N.gcd m := Int.dvd_gcd (hN ▸ Int.dvd_mul_of_dvd_left gp) gm
  rw [coprime] at gN
  have unit : sigma.gcd m = 1 := Nat.eq_one_of_dvd_one gN
  have limit : s^2 < N := by
    have := Int.mul_self_le_mul_self (by omega : 0 ≤ s) hsp
    have := Int.mul_lt_mul_of_pos_left hq (by omega : 0 < p)
    grind
  refine ⟨s,sigma,start,hs,limit,hsp,hend,by omega,by dsimp [sigma]; omega,unit,cell,?_⟩
  intro u v red
  have posN : 0 < N := hN ▸ Int.mul_pos (by omega) (by omega)
  exact window_index hs (by have := Int.mul_pos hm hm; grind)
    (center_bound hN (by omega) posN ht hm hs hsp hend hL cap red)
    (stationary u hN hsig hm unit cell)

/-- Integer square root on nonnegative inputs. -/
def isqrt (x : Int) : Int := x.toNat.sqrt

private theorem isqrt_spec {x : Int} (hx : 0 ≤ x) :
    0 ≤ isqrt x ∧ (isqrt x)^2 ≤ x ∧ x < (isqrt x+1)^2 := by
  let n := x.toNat
  have e : (n : Int) = x := by omega
  have lo : (n.sqrt : Int)*(n.sqrt : Int) ≤ (n : Int) := by exact_mod_cast Nat.sqrt_le n
  have hi : (n : Int) < ((n.sqrt : Int)+1)*((n.sqrt : Int)+1) := by
    exact_mod_cast Nat.lt_succ_sqrt n
  change 0 ≤ (n.sqrt : Int) ∧ (n.sqrt : Int)^2 ≤ x ∧ x < ((n.sqrt : Int)+1)^2
  constructor
  · omega
  · grind

/-- The exact radius computed by covering_lambda, using integer division. -/
def radius (N m t : Int) : Int :=
  let d := (m*t)^3
  let r := isqrt (16*N/d)
  if r^2*d = 16*N then r else r+1

theorem radius_spec {N m t : Int} (hN : 0 < N) (hm : 0 < m) (ht : 0 < t) :
    0 ≤ radius N m t ∧ 16*N ≤ (radius N m t)^2*(m*t)^3 := by
  let d := (m*t)^3
  have hmt := Int.mul_pos hm ht
  have hd : 0 < d := by
    have := Int.mul_pos (Int.mul_pos hmt hmt) hmt
    dsimp [d]; grind
  have hfloor : 0 ≤ 16*N/d := Int.ediv_nonneg (by omega) (by omega)
  obtain ⟨rpos,_,hi⟩ := isqrt_spec hfloor
  have upper := (Int.ediv_lt_iff_lt_mul hd).mp hi
  simp only [radius]
  dsimp only [d] at upper rpos
  split <;> change _ ∧ _ <;> constructor <;> first | assumption | omega

private theorem isqrt_square {z : Int} (hz : 0 ≤ z) : isqrt (z^2) = z := by
  obtain ⟨hr,lo,hi⟩ := isqrt_spec (Int.sq_nonneg z)
  have hle := le_of_sq hz lo
  apply Int.le_antisymm hle
  apply Classical.byContradiction
  intro h
  have hlt := Int.mul_self_le_mul_self (show 0 ≤ isqrt (z^2)+1 by omega)
    (show isqrt (z^2)+1 ≤ z by omega)
  grind

/-- Candidate pairs in (p,q) order. Both root assignments
are tried, and axis rows use a single exact quotient. -/
def decoderCandidates (N a b U : Int) : List (Int × Int) :=
  if a = 0 then
    let p := U/b
    [(p,N/p)]
  else if b = 0 then
    let q := U/a
    [(N/q,q)]
  else
    let d := isqrt (U^2-4*a*b*N)
    let hi := (U+d)/2
    let lo := (U-d)/2
    [(lo/b,hi/a),(hi/b,lo/a)]

/-- Keep only proper splits that reproduce the supplied sum. -/
def decode (N a b U : Int) :=
  (decoderCandidates N a b U).filter fun (p,q) =>
    decide (1 < p ∧ 1 < q ∧ p*q = N ∧ a*q+b*p = U)

theorem true_witness_decodes {N a b p q : Int} (hN : N = p*q)
    (hp : 1 < p) (hq : 1 < q) (nz : a ≠ 0 ∨ b ≠ 0) :
    (p,q) ∈ decode N a b (a*q+b*p) := by
  simp only [decode,List.mem_filter]
  refine ⟨?_, by simp [hN,hp,hq]⟩
  unfold decoderCandidates
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by omega
    simp [ha,hb,hN,show p ≠ 0 by omega]
  · by_cases hb : b = 0
    · simp [ha,hb,hN,show q ≠ 0 by omega]
    · simp only [ha,hb,ite_false]
      have disc : (a*q+b*p)^2-4*a*b*N = (a*q-b*p)^2 := by rw [hN]; grind
      rw [disc]
      by_cases order : b*p ≤ a*q
      · rw [isqrt_square (show 0 ≤ a*q-b*p by omega)]
        have hi : (a*q+b*p+(a*q-b*p))/2 = a*q := by omega
        have lo : (a*q+b*p-(a*q-b*p))/2 = b*p := by omega
        simp [hi,lo,ha,hb]
      · have sq : (a*q-b*p)^2 = (b*p-a*q)^2 := by grind
        rw [sq,isqrt_square (show 0 ≤ b*p-a*q by omega)]
        have hi : (a*q+b*p+(b*p-a*q))/2 = b*p := by omega
        have lo : (a*q+b*p-(b*p-a*q))/2 = a*q := by omega
        simp [hi,lo,ha,hb]

/-- End-to-end existence at the implementation's public radius. The row exists
by reduction, the progression reaches its witness, and the verified decoder
includes the original ordered factors. -/
theorem full_family_recovery {N m t p q : Int} (hN : N = p*q) (hp : 1 < p)
    (hq : p < q) (hm : 0 < m) (ht : 0 < t) (coprime : N.gcd m = 1) :
    ∃ s sigma u v i, Start t s ∧ 0 < s ∧ s^2 < N ∧ s ≤ p ∧ p < nextStart t s ∧
      1 ≤ sigma ∧ sigma ≤ m ∧ sigma.gcd m = 1 ∧ m ∣ p-sigma ∧
      (u,v) = (basis N t s m (gamma N m sigma)).val ∧ 0 ≤ i ∧ i ≤ 2*radius N m t ∧
      let b := u.b m (gamma N m sigma)
      let U := rowOffset N m s sigma (radius N m t) u + m^2*i
      U = u.a*q+b*p ∧ (p,q) ∈ decode N u.a b U := by
  have posN : 0 < N := hN ▸ Int.mul_pos (by omega) (by omega)
  obtain ⟨posL,cap⟩ := radius_spec posN hm ht
  obtain ⟨s,sigma,start,hs,limit,hsp,hend,lo,hi,unit,cell,covers⟩ :=
    full_family_coverage hN hp hq hm ht coprime posL cap
  let row := basis N t s m (gamma N m sigma)
  let u := row.val.1
  let v := row.val.2
  have red : Reduced N t s m (gamma N m sigma) u v := row.property
  obtain ⟨i,ilo,ihi,hit⟩ := covers u v red
  refine ⟨s,sigma,u,v,i,start,hs,limit,hsp,hend,lo,hi,unit,cell,rfl,ilo,ihi,hit.symm,?_⟩
  rw [← hit]
  apply true_witness_decodes hN hp (by omega)
  by_cases ha : u.a = 0
  · right
    intro hb
    unfold Vec.b at hb
    rw [ha] at hb
    have hk : u.k = 0 := by have := Int.mul_eq_zero.mp (show u.k*m = 0 by simpa using hb); omega
    have hd := red.unimodular
    simp [ha,hk] at hd
  · exact Or.inl ha

end RSA.CoverageCore
