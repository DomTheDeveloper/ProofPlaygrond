module
public import HalfRow
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public section
namespace PascalInformation

/-- Read the half-count precision one bit at a time, starting from the known odd bit. -/
@[expose] def liftRoot (N C : ℤ) : ℕ → ℤ
  | 0 => 1
  | k+1 =>
    let x := liftRoot N C k
    if (2:ℤ)^(k+2) ∣ residual N C x then x else x+2^(k+1)

theorem liftRoot_spec (N C : ℤ) (k : ℕ) :
    Odd (liftRoot N C k) ∧ (2:ℤ)^(k+1) ∣ residual N C (liftRoot N C k) ∧
    0≤liftRoot N C k ∧ liftRoot N C k<2^(k+1) := by
  induction k with
  | zero =>
    simp only [liftRoot]
    refine ⟨⟨0,by decide⟩,⟨C-N,?_⟩,by decide,by decide⟩
    simp [residual]; ring
  | succ k ih =>
    obtain ⟨odd,divides,nonneg,lt⟩ := ih
    obtain ⟨w,hw⟩ := divides
    let x := liftRoot N C k
    let M : ℤ := 2^(k+1)
    have hm : M=2*(2:ℤ)^k := by dsimp [M]; ring
    have pos : 0<M := by dsimp [M]; positivity
    have twice : (2:ℤ)^(k+2) = 2*M := by dsimp [M]; ring
    change Odd (if (2:ℤ)^(k+2) ∣ residual N C x then x else x+M) ∧ _
    simp only [liftRoot,twice]
    change Odd (if 2*M ∣ residual N C x then x else x+M) ∧
       2*M ∣ residual N C (if 2*M ∣ residual N C x then x else x+M) ∧
       0≤(if 2*M ∣ residual N C x then x else x+M) ∧
       (if 2*M ∣ residual N C x then x else x+M)<2*M
    change 0≤x at nonneg
    change x<M at lt
    change residual N C x = M*w at hw
    by_cases h : 2*M ∣ residual N C x
    · simp only [ite_eq_left h]
      exact ⟨odd,h,nonneg,by omega⟩
    · simp only [ite_eq_right h]
      have now : ¬ Even w := by
        rintro ⟨z,hz⟩
        exact h ⟨z,by rw [hw,hz]; ring⟩
      obtain ⟨z,hz⟩ := Int.not_even_iff_odd.mp now
      obtain ⟨y,hy⟩ := odd
      change x=2*y+1 at hy
      refine ⟨⟨y+2^k,by rw [hy,hm]; ring⟩,⟨z+x+C+2^k,?_⟩,by omega,by omega⟩
      rw [newtonEquation,hw,hz,hm]
      ring

theorem lift_recovers_prefix {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : q<p)
    (bal : p<2*q) (odd : Odd (p*q)) (oq : Odd (q:ℤ)) (k : ℕ) (c : ℤ) :
    (2:ℤ)^k ∣ c-halfCount (p*q) ↔
      (2:ℤ)^(k+1) ∣ liftRoot (p*q) c k-q := by
  obtain ⟨o,root,_⟩ := liftRoot_spec (p*q) c k
  exact oddRootError o oq k root (by rw [smallerRoot hp hq ord bal odd]; exact dvd_zero _)

#print axioms PascalInformation.liftRoot_spec
#print axioms PascalInformation.lift_recovers_prefix
end PascalInformation
