module

public import SawtoothRegulator.Measured
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section
namespace SawtoothRegulator.Lanes

theorem two_coprime_odd (x : ℤ) (h : x%2=1) : IsCoprime (2:ℤ) x := by
  refine ⟨-(x/2),1,?_⟩
  omega

theorem dyadic_lanes (A r : ℤ) (e : ℕ) (ha : A%2=1) (hr : r%2=1)
    (eq : (2:ℤ)^(e+2) ∣ A^2-r^2) :
    (2:ℤ)^(e+1) ∣ A-r ∨ (2:ℤ)^(e+1) ∣ A+r := by
  let x := (A-r)/2
  let y := (A+r)/2
  have hx : A-r=2*x := by dsimp [x]; omega
  have hy : A+r=2*y := by dsimp [y]; omega
  have diff : y-x=r := by omega
  have mult : A^2-r^2=4*(x*y) := by
    calc A^2-r^2=(A-r)*(A+r) := by ring
         _=4*(x*y) := by rw [hx,hy]; ring
  obtain ⟨t,ht⟩ := eq
  rw [pow_add,mult] at ht
  have dvd : (2:ℤ)^e ∣ x*y := ⟨t,by nlinarith only [ht]⟩
  by_cases ox : x%2=1
  · have d := ((two_coprime_odd x ox).pow_left (m := e)).dvd_of_dvd_mul_left dvd
    exact Or.inr (by rw [hy,pow_succ,mul_comm ((2:ℤ)^e)]; exact mul_dvd_mul_left 2 d)
  · have oy : y%2=1 := by omega
    have d := ((two_coprime_odd y oy).pow_left (m := e)).dvd_of_dvd_mul_right dvd
    exact Or.inl (by rw [hx,pow_succ,mul_comm ((2:ℤ)^e)]; exact mul_dvd_mul_left 2 d)

def laneEmpty (N u v first step : ℤ) (count : ℕ) : Prop :=
  ∀ k : ℕ, k<count → ¬IsSquare ((first+step*k)^2-u*v*N)

theorem lane_excludes (p q u v A B first step : ℤ) (k count : ℕ)
    (absent : laneEmpty (p*q) u v first step count) (hk : k<count)
    (ha : 2*A=u*p+v*q) (hb : 2*B=u*p-v*q) : A ≠ first+step*k := by
  intro eq
  apply absent k hk
  rw [←eq,half_square ha hb]; exact ⟨B,pow_two B⟩

def localNormTest (d c : ℤ) (m : ℕ) : Bool :=
  (List.range m).all fun x => (List.range m).all fun y =>
    decide (((x:ℤ)^2-d*(y:ℤ)^2-c)%(m:ℤ) ≠ 0)

theorem local_norm_obstruction {d c : ℤ} {m : ℕ} (hm : 0<m) (reject : localNormTest d c m=true)
    (x y : ℤ) : x^2-d*y^2≠c := by
  intro h
  have mpos : (0:ℤ)<m := by exact_mod_cast hm
  let rx := x%(m:ℤ); let ry := y%(m:ℤ)
  have lx : 0≤rx := Int.emod_nonneg _ (by omega)
  have ux : rx<(m:ℤ) := Int.emod_lt_of_pos _ mpos
  have ly : 0≤ry := Int.emod_nonneg _ (by omega)
  have uy : ry<(m:ℤ) := Int.emod_lt_of_pos _ mpos
  have qx : (rx.toNat:ℤ)=rx := Int.toNat_of_nonneg lx
  have qy : (ry.toNat:ℤ)=ry := Int.toNat_of_nonneg ly
  have r := List.all_eq_true.mp (List.all_eq_true.mp reject rx.toNat (List.mem_range.mpr (by omega)))
      ry.toNat (List.mem_range.mpr (by omega))
  apply of_decide_eq_true r
  rw [qx,qy]
  have ex : rx ≡ x [ZMOD (m:ℤ)] := by change (x%_)%_=_; simp
  have ey : ry ≡ y [ZMOD (m:ℤ)] := by change (y%_)%_=_; simp
  have z := (((ex.pow 2).sub ((Int.ModEq.refl d).mul (ey.pow 2))).sub (Int.ModEq.refl c))
  simpa [Int.ModEq,h] using z

end SawtoothRegulator.Lanes

