module

public import FactoringLean.Row
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section
namespace PascalInformation
open Finset FactoringLean.Row

def halfCount (N : ℕ) : ℕ := ((support N).filter fun j => 2*j<N).card

private theorem supportBound {n j : ℕ} (h : j∈support n) : j≤n := by
  have b := Finset.mem_range.mp (Finset.mem_filter.mp h).1
  omega

private theorem reflect {n j : ℕ} (h : j∈support n) : n-j∈support n := by
  have le := supportBound h
  have nz := (Finset.mem_filter.mp h).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa [Nat.choose_symm le] using nz⟩

theorem half_card {n : ℕ} (odd : Odd n) : 2 * halfCount n = (support n).card := by
  obtain ⟨z,hz⟩ := odd
  let good := fun i : ℕ => 2*i<n
  have eq : ((support n).filter good).card = ((support n).filter (fun i => ¬good i)).card := by
    apply Finset.card_bij' (fun j _ => n-j) (fun j _ => n-j)
    · intro j hj
      obtain ⟨mem,lo⟩ := Finset.mem_filter.mp hj
      have le := supportBound mem
      exact Finset.mem_filter.mpr ⟨reflect mem, by dsimp [good] at *; omega⟩
    · intro j hj
      obtain ⟨mem,hi⟩ := Finset.mem_filter.mp hj
      have le := supportBound mem
      exact Finset.mem_filter.mpr ⟨reflect mem, by dsimp [good] at *; omega⟩
    · intro j hj
      have := supportBound (Finset.mem_filter.mp hj).1
      omega
    · intro j hj
      have := supportBound (Finset.mem_filter.mp hj).1
      omega
  have count := Finset.card_filter_add_card_filter_not (s := support n) good
  change 2*((support n).filter good).card = _
  omega

theorem balanced_count {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : q<p)
    (bal : p<2*q) (odd : Odd (p*q)) : 2*halfCount (p*q)+q = 2*p+1 := by
  have h1 := half_card odd
  have h2 := support_count hp hq ord bal
  omega

@[expose] def residual (N C x : ℤ) : ℤ := x^2+(2*C-1)*x-2*N

theorem smallerRoot {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : q<p)
    (bal : p<2*q) (odd : Odd (p*q)) : residual (p*q) (halfCount (p*q)) q = 0 := by
  have e := balanced_count hp hq ord bal odd
  zify at e
  unfold residual
  nlinarith only [congrArg (fun z : ℤ => (q:ℤ)*z) e]

/-- The difference of the two residuals factors into an odd unit times the difference of roots. -/
theorem oddRootError {N C D x y : ℤ} (hx : Odd x) (hy : Odd y) (k : ℕ)
    (rootX : (2:ℤ)^(k+1) ∣ residual N C x) (rootY : (2:ℤ)^(k+1) ∣ residual N D y) :
    ((2:ℤ)^k ∣ C-D) ↔ ((2:ℤ)^(k+1) ∣ x-y) := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  have un : IsCoprime (2:ℤ) (x+y+2*C-1) :=
    ⟨-(u+v+C),1,by rw [hu,hv]; ring⟩
  have uy : IsCoprime (2:ℤ) y := ⟨-v,1,by rw [hv]; ring⟩
  have ident : residual N C x-residual N D y = (x-y)*(x+y+2*C-1)+2*(C-D)*y := by
    unfold residual; ring
  have both := dvd_sub rootX rootY
  rw [ident] at both
  constructor
  · intro h
    obtain ⟨z,hz⟩ := h
    have side : (2:ℤ)^(k+1) ∣ 2*(C-D)*y := ⟨z*y,by rw [hz,pow_succ]; ring⟩
    exact un.pow_left.dvd_of_dvd_mul_right ((dvd_add_left side).mp both)
  · intro h
    have main := dvd_mul_of_dvd_left h (x+y+2*C-1)
    have cut : (2:ℤ)^(k+1) ∣ 2*(C-D)*y := (dvd_add_right main).mp both
    have edge := uy.pow_left.dvd_of_dvd_mul_right cut
    obtain ⟨z,hz⟩ := edge
    refine ⟨z, ?_⟩
    rw [pow_succ] at hz
    nlinarith only [hz]

theorem newtonEquation (N C x h : ℤ) :
    residual N C (x+h) = residual N C x + h*(2*x+2*C-1) + h^2 := by
  unfold residual
  ring

#print axioms PascalInformation.half_card
#print axioms PascalInformation.balanced_count
#print axioms PascalInformation.smallerRoot
#print axioms PascalInformation.oddRootError
#print axioms PascalInformation.newtonEquation
end PascalInformation
