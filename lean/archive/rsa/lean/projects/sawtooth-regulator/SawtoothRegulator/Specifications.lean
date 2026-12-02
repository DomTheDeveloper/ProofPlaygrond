module

public import SawtoothRegulator.Infrastructure
public import SawtoothRegulator.Search

@[expose] public section
namespace SawtoothRegulator.Specifications
noncomputable section

/-- External analytic inputs are typed propositions, with the admissible radicands supplied explicitly. -/
def SmoothRemainder (N X : ℕ) : Prop :=
  |Analytic.dirichletOne N-Analytic.smoothSum N X|≤Analytic.smoothedTail (4*N) X

def PrimePowerEstimate (D X L f : ℝ) : Prop :=
  |Real.log L-f|≤Analytic.primePowerError D X

def logSine (D : ℕ) (χ : ℕ → ℤ) : ℝ :=
  -(∑ a ∈ Finset.Ico 1 D, (χ a:ℝ)*Real.log (2*Real.sin (Real.pi*a/D)))/Real.sqrt D

def gridCoefficient (g s : ℕ) := Nat.floor ((s:ℝ)*Real.log g/Real.log 2)
def gridRatio (c s : ℕ) : ℝ := (2:ℝ)^((c:ℝ)/s)
def upperWeight (n X : ℝ) := (max (1-n/X) 0)^2
def centerRadius (D X : ℝ) := Analytic.primePowerError D X
def scaledGenusError (d g Llo Lhi : ℝ) := Real.sqrt d*(Lhi-Llo)/g

theorem genus_twist_ratio {d ell g : ℝ} (hd : 0≤d) (he : 0<ell) (hg : g≠0) :
    (2*g)/Real.sqrt (ell*d)*Real.sqrt d = (2*g)/Real.sqrt ell ∨ d=0 := by
  by_cases h : d=0
  · exact Or.inr h
  · left; rw [Real.sqrt_mul he.le]
    field_simp [Real.sqrt_ne_zero'.mpr he,Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne hd (Ne.symm h))]

def twistLimit (C : ℝ) (N : ℕ) := Nat.ceil (C*(Real.log (8*N))^2)
def admissible (N m : ℕ) := 0<m ∧ Squarefree (m*N) ∧ m.Coprime N ∧ m*N%4=3
def centerSuccess (N Q : ℕ) := properFactor N (Nat.gcd Q N)
def boundedTwistCoverage (C : ℝ) (center : ℕ → ℕ → ℕ) : Prop :=
  ∀ N p q, Search.Balanced N p q →
  ∃ m, admissible N m ∧ m≤(twistLimit C N)^2 ∧ centerSuccess N (center N m)

def pascalPlateau (p q t : ℤ) := if t<q then 1 else if t<p then p*q+1-p else p*q+1-p-q

theorem plateau_parity {p q t : ℤ} (pq : q<p) (hp : p%2=1) (hq : q%2=1) :
    pascalPlateau p q t%2 = if t<p then 1 else 0 := by
  have prod : (p*q)%2=1 := by rw [Int.mul_emod,hp,hq]; decide
  unfold pascalPlateau
  split_ifs <;> omega

def fourCos (k : ℕ) : ℤ := match k%4 with
  | 0 => 1 | 2 => -1 | _ => 0
def foldFourNumerator (M r : ℕ) : ℤ :=
  (-1:ℤ)^r*2^M+2^(M/2+1)*fourCos (M/2+r)

def liftAreaThreshold (W H K : ℕ) := W*H<K
def ratioDensityBound (favorable total : ℕ) (bits : ℕ) := favorable*2^bits<total
def oddClassFraction (excluded bits : ℕ) : ℚ := (excluded:ℚ)/2^(bits-1)

theorem exclusion_fraction : oddClassFraction 174 494=174/(2:ℚ)^493 := rfl

theorem bound_at_cost_balance {X d : ℝ} (pos : 0<X) (choice : X^5=d) :
    d/X^4=X := by rw [←choice]; field_simp

end
end SawtoothRegulator.Specifications

