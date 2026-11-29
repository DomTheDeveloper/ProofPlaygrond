import Init

/- Lean 4.33.1, core library. Prime certificates and analytic ball enclosures
   have separate replay programs. -/
namespace ToothLimit
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 4096

/-- The difference between the two crossed products is h*d. -/
theorem crossGap (p q h a b d : Nat) (rel : b*p = a*q+d) :
    p*(q+b*h) = (p+a*h)*q + h*d := by
  calc
    p*(q+b*h) = p*q + h*(b*p) := by rw [Nat.mul_add]; ac_rfl
    _ = p*q + h*(a*q+d) := by rw [rel]
    _ = (p+a*h)*q + h*d := by simp only [Nat.mul_add, Nat.add_mul]; ac_rfl

/-- For four nonzero residues spaced by a nonzero h, a crossed determinant
    nonzero modulo three forces a or b to vanish modulo three. -/
theorem modThreeObstruction : ∀ a b h p q : Fin 3,
    h ≠ 0 → p ≠ 0 → q ≠ 0 → p+a*h ≠ 0 → q+b*h ≠ 0 →
    b*p ≠ a*q → a=0 ∨ b=0 := by decide

/-- Any common summary gives the same classifier output on a matched pair. -/
theorem commonInput {X Y : Type} (score : X → Y) (label : X → Bool) (x y : X)
    (he : score x = score y) (hl : label x ≠ label y) :
    ¬ ∃ rule : Y → Bool, ∀ u, rule (score u) = label u := by
  rintro ⟨rule, works⟩
  exact hl ((works x).symm.trans ((congrArg rule he).trans (works y)))

/-- For two sample values, equal observations and distinct classifications
    force exactly one error for any deterministic binary prediction. -/
theorem oneMiss (prediction left right : Bool) (h : left ≠ right) :
    (prediction = left ∧ prediction ≠ right) ∨
    (prediction ≠ left ∧ prediction = right) := by
  cases prediction <;> cases left <;> cases right <;> simp_all

def cut : Nat := 15*2^1020
def summary (h k p q : Nat) : Nat × Nat × Nat × Nat :=
  (p*q/2^(k+1), p*q%2^k, p%2^h, q%2^h)

#print axioms crossGap
#print axioms modThreeObstruction
#print axioms commonInput

/-- At a product bin collect left and right class masses for each source.
    With source identity the observer can choose the better side for each source. -/
def totalBy (f : Nat × Nat → Nat) (xs : List (Nat × Nat)) : Nat :=
  (xs.map f).sum

theorem nonnegParts (l r : Nat) :
    l = min l r + (l-r) ∧ r = min l r + (r-l) ∧
    max l r = min l r + (l-r) + (r-l) := by omega

theorem summedParts (xs : List (Nat × Nat)) :
    totalBy Prod.fst xs = totalBy (fun u => min u.1 u.2) xs + totalBy (fun u => u.1-u.2) xs ∧
    totalBy Prod.snd xs = totalBy (fun u => min u.1 u.2) xs + totalBy (fun u => u.2-u.1) xs ∧
    totalBy (fun u => max u.1 u.2) xs =
      totalBy (fun u => min u.1 u.2) xs + totalBy (fun u => u.1-u.2) xs +
      totalBy (fun u => u.2-u.1) xs := by
  induction xs with
  | nil => simp [totalBy]
  | cons u xs ih =>
    have h := nonnegParts u.1 u.2
    rcases h with ⟨hl, hr, hm⟩
    rcases ih with ⟨il, ir, im⟩
    simp only [totalBy, List.map_cons, List.sum_cons] at *
    omega

/-- Exact gain from source labels at one bin, equal to the smaller of the two
    aggregate opposing margins. Applies to any number of integer count rows. -/
theorem identityGain (xs : List (Nat × Nat)) :
    totalBy (fun u => max u.1 u.2) xs =
    max (totalBy Prod.fst xs) (totalBy Prod.snd xs) +
      min (totalBy (fun u => u.1-u.2) xs) (totalBy (fun u => u.2-u.1) xs) := by
  obtain ⟨hl, hr, hm⟩ := summedParts xs
  omega

#print axioms identityGain

/-- Cleared-denominator form of the two-crossing invariant.  The calculus
    deriving x and y from the sampling law is in the report. -/
theorem twoCrossings (x y c g s t m n : Nat) (hn : 0<n)
    (hg : g*g=s*t) (hx : x*n=c*g*m) (hy : y*(m*m)=t*(n*n)) :
    x*x*y = c*c*s*t*t := by
  have eqn : (x*x*y)*(n*n) = (c*c*s*t*t)*(n*n) := by
    calc
      (x*x*y)*(n*n) = (x*n)*(x*n)*y := by ac_rfl
      _ = (c*g*m)*(c*g*m)*y := by rw [hx]
      _ = (c*c)*(g*g)*(y*(m*m)) := by ac_rfl
      _ = (c*c)*(s*t)*(t*(n*n)) := by rw [hg,hy]
      _ = (c*c*s*t*t)*(n*n) := by ac_rfl
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hn hn) eqn

#print axioms twoCrossings

namespace Separated
def leftP : Nat := 0x9607f706fe92163416d70c2a3a15c0f52efde3613a14c8e3525752bb5ef98286a6420e1fbc1e4d0aea8b517a6c91a7e7327f052bb3fb7ed4bf3f3e7c58b6582f2d85af7d1e00a7b3570fe069bb40e267cb019fe959ed2cf1c3eb6fb6bfb8363fe6d5161909ceeb23abfa2057f0c9349c7edabfbd338898d16a9e512b8c609d8b
def rightP : Nat := 0x8a07f706fe92163416d70c2a3a15c0f52efde3613a14c8e3525752bb5ef98286a6420e1fbc1e4d0aea8b517a6c91a7e7327f052bb3fb7ed4bf3f3e7c58b6582f2d85af7d1e00a7b3570fe069bb40e267cb019fe959ed2cf1c3eb6fb6bfb8363fe6d5161909ceeb23abfa2057f0c9349c7edabfbd338898d16a9e512b8c609d8b
def leftQ : Nat := 0xe60d4660fd9e25017b66699bb6244198a3a725a20b77f97ade9189e2f39fd98b1518c234e432806786e83276b4f2c2815429089e2bf87e0d3ebebd79e92fe84ea134247b320117803bc520b03816ceacfd02b52f95e0a03d9bddba3094ddafbfd60dcf7f1058dd3b73f635e7e6a4ad04d36c94e6008e5407b1b2874894a10691
def rightQ : Nat := 0xfa0d4660fd9e25017b66699bb6244198a3a725a20b77f97ade9189e2f39fd98b1518c234e432806786e83276b4f2c2815429089e2bf87e0d3ebebd79e92fe84ea134247b320117803bc520b03816ceacfd02b52f95e0a03d9bddba3094ddafbfd60dcf7f1058dd3b73f635e7e6a4ad04d36c94e6008e5407b1b2874894a10691
def root : Nat := 0xb9c82e653d5509f3a96f04a291007cb382492c5c33e14b320ce8adbec70598aad46e0617aa0190226ef08f431ba1b23edfd26349121fb1bf1d93d591346e11804be77e4743cc24696d0c2a9e2db8355227fb7a3d466a214553326d4aeec3f1411106f7f623ce554f94e14b69a02feb04e2b3ac3408ff5b7842dd933b37511eb5
def t0 : Nat := 0xb9c82e653d5509f3a96f04a291007cb382492c5c33e14b320ce8adbec70598aad46e0617aa0190226ef08f431ba1b23edfd26349121fb1bf1d93d591346e11804be77e4743cc24696d0c2a9e2db8355227fb7a3d466a214553326d4aeec3f1411106f7f623ce554f94e14b69a02feb04e2b3ac3408ff5b7842dd933b3751181b
def t1 : Nat := 0xb9c82e653d5509f3a96f04a291007cb382492c5c33e14b320ce8adbec70598aad46e0617aa0190226ef08f431ba1b23edfd26349121fb1bf1d93d591346e11804be77e4743cc24696d0c2a9e2db8355227fb7a3d466a214553326d4aeec3f1411106f7f623ce554f94e14b69a02feb04e2b3ac3408ff5b7842dd933b37511d75
def t2 : Nat := 0xb9c82e653d5509f3a96f04a291007cb382492c5c33e14b320ce8adbec70598aad46e0617aa0190226ef08f431ba1b23edfd26349121fb1bf1d93d591346e11804be77e4743cc24696d0c2a9e2db8355227fb7a3d466a214553326d4aeec3f1411106f7f623ce554f94e14b69a02feb04e2b3ac3408ff5b7842dd933b37512289

def leftN : Nat := leftP*leftQ
def rightN : Nat := rightP*rightQ
theorem size : 2^2047 ≤ leftN ∧ leftN < rightN ∧ rightN < 2^2048 := by decide
theorem ordered : 2^1023 ≤ rightP ∧ rightP < leftP ∧ leftP < leftQ ∧
    leftQ < rightQ ∧ rightQ < 2^1024 := by decide
theorem fork : leftQ / 2^1021 = 7 ∧ rightQ / 2^1021 = 7 ∧ leftQ < cut ∧ cut < rightQ := by decide
theorem sharedRoot : root*root ≤ leftN ∧ rightN < (root+1)*(root+1) := by decide
theorem sharedTips : t0*t1 < leftN ∧ rightN < t1*t2 := by decide
theorem publicBit : leftN ^^^ rightN = 2^1020 ∧ rightN-leftN = 2^1020 := by decide
theorem sameSummary : summary 1018 1020 leftP leftQ = summary 1018 1020 rightP rightQ := by decide
theorem primeGaps : leftP-rightP = 3*2^1018 ∧ rightQ-leftQ = 5*2^1018 := by decide
#print axioms sharedRoot
#print axioms sharedTips
#print axioms publicBit
#print axioms sameSummary
end Separated

namespace Band
def leftP : Nat := 0xbc63f49a9ce2ab2feef778d18f3276b6d79f5d75ebb4a1c822b25141b80319104f922a9e641254844b8944ad060738dfb2a8e8e275288541d04a27b93ef1e8279d82a9be0b73d37e17ae370f445d1821483c92108946ef96fc7ba3e782f191e01c5509fda7d58dd6b683ca330c621e97a25df8c0d5ec7599da24c287a6f8d517
def rightP : Nat := 0xb6a3f49a9ce2ab2feef778d18f3276b6d79f5d75ebb4a1c822b25141b80319104f922a9e641254844b8944ad060738dfb2a8e8e275288541d04a27b93ef1e8279d82a9be0b73d37e17ae370f445d1821483c92108946ef96fc7ba3e782f191e01c5509fda7d58dd6b683ca330c621e97a25df8c0d5ec7599da24c287a6f8d517
def leftQ : Nat := 0xee3a07657eb859b8f4e9befb13d28495724a4d62284fc7e3a7b0ef8d5f51f42b892df4ce98c9feef576521ecd035f123c7a4aa32828de5773c3433d03bd75b55103b202f895f6ce7404769354e0a1f7953175a585a037b4a80fa50391a19b324517a0d081290fbca25b707bd05058c13b2644f9759d040595f5156c732d54277
def rightQ : Nat := 0xf5ba07657eb859b8f4e9befb13d28495724a4d62284fc7e3a7b0ef8d5f51f42b892df4ce98c9feef576521ecd035f123c7a4aa32828de5773c3433d03bd75b55103b202f895f6ce7404769354e0a1f7953175a585a037b4a80fa50391a19b324517a0d081290fbca25b707bd05058c13b2644f9759d040595f5156c732d54277
def root : Nat := 0xd3d91f2612c29ee1c1a81e6487b8d947f185ae67eaa0a0df9d20a6676fbb0acc1c457c960525996d4a76d74c19d5dfa1faaa2f3358c4109a05fb7daa9d07aae028d1f939258d9657c4544953ffa2bde27d686c7242092707bd8e933040b2c80b0522a10d34ef811c4c7b81bdb9a1d6ecd3067fb4844c838f4d9ea9d89f6d1cf6
def t0 : Nat := 0xd3d91f2612c29ee1c1a81e6487b8d947f185ae67eaa0a0df9d20a6676fbb0acc1c457c960525996d4a76d74c19d5dfa1faaa2f3358c4109a05fb7daa9d07aae028d1f939258d9657c4544953ffa2bde27d686c7242092707bd8e933040b2c80b0522a10d34ef811c4c7b81bdb9a1d6ecd3067fb4844c838f4d9ea9d89f6d1ae5
def t1 : Nat := 0xd3d91f2612c29ee1c1a81e6487b8d947f185ae67eaa0a0df9d20a6676fbb0acc1c457c960525996d4a76d74c19d5dfa1faaa2f3358c4109a05fb7daa9d07aae028d1f939258d9657c4544953ffa2bde27d686c7242092707bd8e933040b2c80b0522a10d34ef811c4c7b81bdb9a1d6ecd3067fb4844c838f4d9ea9d89f6d1ee1
def t2 : Nat := 0xd3d91f2612c29ee1c1a81e6487b8d947f185ae67eaa0a0df9d20a6676fbb0acc1c457c960525996d4a76d74c19d5dfa1faaa2f3358c4109a05fb7daa9d07aae028d1f939258d9657c4544953ffa2bde27d686c7242092707bd8e933040b2c80b0522a10d34ef811c4c7b81bdb9a1d6ecd3067fb4844c838f4d9ea9d89f6d1ee7

def leftN : Nat := leftP*leftQ
def rightN : Nat := rightP*rightQ
theorem size : 2^2047 ≤ leftN ∧ leftN < rightN ∧ rightN < 2^2048 := by decide
theorem ordered : 2^1023 ≤ rightP ∧ rightP < leftP ∧ leftP < leftQ ∧
    leftQ < rightQ ∧ rightQ < 2^1024 := by decide
theorem fork : leftQ / 2^1021 = 7 ∧ rightQ / 2^1021 = 7 ∧ leftQ < cut ∧ cut < rightQ := by decide
theorem sharedRoot : root*root ≤ leftN ∧ rightN < (root+1)*(root+1) := by decide
theorem sharedTips : t0*t1 < leftN ∧ rightN < t1*t2 := by decide
theorem publicBit : leftN ^^^ rightN = 2^1014 ∧ rightN-leftN = 2^1014 := by decide
theorem sameSummary : summary 1014 1014 leftP leftQ = summary 1014 1014 rightP rightQ := by decide
theorem primeGaps : leftP-rightP = 23*2^1014 ∧ rightQ-leftQ = 30*2^1014 := by decide

theorem narrowSource : 1457*2^1013 ≤ rightP ∧ leftP < 1511*2^1013 := by decide
theorem inOverlap : 1457*2^1013*cut ≤ leftN ∧ rightN < 1511*2^1013*cut := by decide
theorem sameModelChoice : cut^2*(1457*2^1013)*(1511*2^1013) < leftN^2 ∧
    cut^2*(1457*2^1013)*(1511*2^1013) < rightN^2 := by decide
#print axioms sharedRoot
#print axioms sharedTips
#print axioms publicBit
#print axioms sameSummary
end Band

end ToothLimit
