import Std

/- Integer algebra used by the reciprocal-frequency recovery and CRT decoders. -/
namespace InversePhase

theorem centered_scale (R N : Int) (hu : 2*R ≤ N) :
    3*R ≤ N ∨ (0 ≤ N-2*R ∧ 3*(N-2*R) ≤ N) := by omega

theorem nearest_margin (D center trueValue observed : Int) (pos : 0 < D)
    (phase : -D ≤ 3*(trueValue-center) ∧ 3*(trueValue-center) ≤ D)
    (error : -D ≤ 7*(observed-trueValue) ∧ 7*(observed-trueValue) ≤ D) :
    -D < 2*(observed-center) ∧ 2*(observed-center) < D := by omega

/-- Squaring removes the unknown sign of the folded modular angle. -/
theorem reciprocal_residue (m z s R N j V t : Int)
    (hs : s^2 = 1) (hz : m*z = s*R+N*j) (hr : R^2 = t^2+N*V) :
    m ∣ N*V + t^2 - N^2*j^2 := by
  refine ⟨z*(m*z-2*N*j), ?_⟩
  calc
    N*V+t^2-N^2*j^2 = (s*R)^2-(N*j)^2 := by
      rw [Int.mul_pow, hs, hr]; grind
    _ = (m*z-N*j)^2 - (N*j)^2 := by rw [hz]; grind
    _ = m*(z*(m*z-2*N*j)) := by grind

theorem rational_error (M B G Y V k : Int)
    (hm : M=B*G) (hy : Y=V+k*G) : B*Y-k*M=B*V := by
  rw [hm, hy]
  grind

theorem cubic_divisibility (G M x y a b c d : Int)
    (hm : G ∣ M) (hx : G ∣ x-y) :
    G ∣ a*M+(x-y)*(b+c*x+d*x^2) := by
  obtain ⟨m, hm⟩ := hm
  obtain ⟨v, hv⟩ := hx
  refine ⟨a*m+v*(b+c*x+d*x^2), ?_⟩
  rw [hm,hv]
  grind

theorem quartic_divisibility (G M x y a b c d e : Int)
    (hm : G ∣ M) (hx : G ∣ x-y) :
    G^2 ∣ a*M^2+b*M*(x-y)+(x-y)^2*(c+d*x+e*x^2) := by
  obtain ⟨m, hm⟩ := hm
  obtain ⟨v, hv⟩ := hx
  refine ⟨a*m^2+b*m*v+v^2*(c+d*x+e*x^2), ?_⟩
  rw [hm,hv]
  grind

theorem short_value_zero {D value : Int} (div : D ∣ value) (bound : value.natAbs < D.natAbs) :
    value = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs div bound

theorem coherent_difference (A R : Int) : A^2-R^2=(A-R)*(A+R) := by grind

theorem padded_degree_identity (d L h : Int) :
    d*(d-1) - (2*d*L*h-L^2*h*(h+1)) =
    (d-L*h)*(d-L*h-1)+L*h*(L-1) := by grind

/-- A reduced approximation with a large denominator certifies a lower bound on
    the error of every competitor having a smaller denominator. -/
theorem exclude_small_ratios (p q u v b B H : Nat) (a s t : Int)
    (nonzero : 0 < b) (small : b ≤ B) (large : B < v)
    (bez : s*(u:Int)+t*(v:Int)=1)
    (margin : B*((u:Int)*p-(v:Int)*q).natAbs+H*v < p) :
    H < (a*(p:Int)-(b:Int)*q).natAbs := by
  let D : Int := a*v-(b:Int)*u
  have diff : D ≠ 0 := by
    intro h
    have he : (b:Int)*u = a*v := by dsimp [D] at h; omega
    have div : (v:Int) ∣ (b:Int) := by
      refine ⟨s*a+t*b, ?_⟩
      calc
        (b:Int) = (b:Int)*(s*u+t*v) := by rw [bez, Int.mul_one]
        _ = s*((b:Int)*u)+t*(b:Int)*v := by grind
        _ = (v:Int)*(s*a+t*b) := by rw [he]; grind
    have lt : (b:Int).natAbs < (v:Int).natAbs := by simpa using Nat.lt_of_le_of_lt small large
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs div lt
    omega
  have ident : D*(p:Int) = (v:Int)*(a*p-(b:Int)*q) + (-(b:Int))*((u:Int)*p-(v:Int)*q) := by
    dsimp [D]; grind
  have tri := Int.natAbs_add_le ((v:Int)*(a*p-(b:Int)*q)) ((-(b:Int))*((u:Int)*p-(v:Int)*q))
  rw [← ident] at tri
  simp only [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast] at tri
  have pos := Int.natAbs_pos.2 diff
  have hp : p ≤ D.natAbs*p := by simpa using Nat.mul_le_mul_right p pos
  by_cases close : (a*(p:Int)-(b:Int)*q).natAbs ≤ H
  · have hc := Nat.mul_le_mul_left v close
    have hb := Nat.mul_le_mul_right ((u:Int)*p-(v:Int)*q).natAbs small
    rw [Nat.mul_comm H v] at margin
    omega
  · omega

#print axioms reciprocal_residue
#print axioms cubic_divisibility
#print axioms quartic_divisibility
#print axioms short_value_zero
end InversePhase
