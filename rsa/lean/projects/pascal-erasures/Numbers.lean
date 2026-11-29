module
public import Init
public section
namespace PascalErasure
set_option exponentiation.threshold 8192
set_option maxRecDepth 30000

/-- All comparisons below are between positive-denominator fractions, represented
    by their exact numerator and denominator. No floating-point operations occur. -/
structure Fraction where
  n : Nat
  d : Nat

@[expose] def add (a b : Fraction) : Fraction := ⟨a.n*b.d + b.n*a.d, a.d*b.d⟩
@[expose] def mul (a b : Fraction) : Fraction := ⟨a.n*b.n, a.d*b.d⟩
@[expose] def positiveDifference (a b : Fraction) : Fraction := ⟨a.n*b.d-b.n*a.d, a.d*b.d⟩

@[expose] def cost := 1850000
@[expose] def stride := 2^498
@[expose] def halfWidth := 2^1023
@[expose] def exceptional := 4*1025*2^436

@[expose] def anyJ (g : Nat) : Fraction :=
  ⟨cost*(3^g-1)*(exceptional*stride+24*500*356*halfWidth), 2*halfWidth*stride⟩

@[expose] def blockJ (g : Nat) : Fraction :=
  ⟨cost*(2^g-1)*(exceptional*stride+15000*halfWidth), halfWidth*stride⟩

@[expose] def aboveJ (g : Nat) : Fraction :=
  ⟨20*cost*(stride+1)*(2^g-1), stride*stride⟩

abbrev listOK (g L e : Nat) (J : Fraction) : Prop :=
  (cost*L*J.d+J.n*2^g)*2^e < 2^g*J.d

abbrev ambiguityOK (e : Nat) (J : Fraction) : Prop := 2*J.n*2^e < J.d

theorem arbitraryMasks :
    listOK 32 1 11 (anyJ 32) ∧ listOK 64 1 43 (anyJ 64) ∧
    listOK 128 1 107 (anyJ 128) ∧ listOK 192 (2^20) 150 (anyJ 192) := by decide +kernel

theorem consecutiveMasks :
    listOK 252 (2^20) 210 (blockJ 252) ∧ listOK 256 (2^20) 214 (aboveJ 256) ∧
    ambiguityOK 215 (aboveJ 256) ∧ ambiguityOK 23 (aboveJ 448) ∧
    ambiguityOK 353 (anyJ 64) := by decide +kernel

@[expose] def lower : Fraction := ⟨1421,710*1420⟩
@[expose] def upper : Fraction := ⟨1421,709*1418⟩
@[expose] def interval (a b : Fraction) := positiveDifference (mul lower b) (mul upper a)

@[expose] def slab (a b : Fraction) : Fraction :=
  let edge : Fraction := ⟨a.d,2*a.n⟩
  let x := if b.n*edge.d ≤ edge.n*b.d then edge else b
  mul (interval a b) (interval x ⟨1,1⟩)

@[expose] def area : Fraction :=
  let top := interval ⟨71,100⟩ ⟨1,1⟩
  let triangle := mul (mul top top) ⟨1,2⟩
  add triangle (add (slab ⟨1,2⟩ ⟨271,500⟩)
    (add (slab ⟨271,500⟩ ⟨73,125⟩) (add (slab ⟨73,125⟩ ⟨313,500⟩)
    (add (slab ⟨313,500⟩ ⟨167,250⟩) (slab ⟨167,250⟩ ⟨71,100⟩)))))

/-- This is 1/F < 4*area - 1/H after clearing positive denominators. -/
theorem densityArithmetic :
    area.d*(cost+halfWidth) < 4*area.n*cost*halfWidth := by decide +kernel

theorem divisorBudget : 5^55 * (2:Nat)^2048 < 2^(5*436) := by decide
theorem entropySlack : (1850000:Nat)^10 < 2^209 ∧ (10:Nat)*256 < 2^215 := by decide

/-- The final two integer comparisons bound binary entropy at 1% error
    and the resulting number of inspected input positions. -/
theorem adaptiveProbeBudget :
    ambiguityOK 52 (blockJ 410) ∧
    (1850000:Nat)^61 < 2^1270 ∧
    19419*61*2^52 + 10*5*1270*2^52 < 10*61*2046*((2:Nat)^52-1) ∧
    (100:Nat)^1000 < 2^81*99^990 ∧
    (1921:Nat)*1000+2046*10+5*81 < 19419*100 := by decide +kernel

#print axioms arbitraryMasks
#print axioms consecutiveMasks
#print axioms densityArithmetic
#print axioms divisorBudget
#print axioms entropySlack
#print axioms adaptiveProbeBudget
end PascalErasure
