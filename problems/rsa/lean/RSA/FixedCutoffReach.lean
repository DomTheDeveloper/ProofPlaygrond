import Std

/-! Two first-midpoint obstructions, with local square witnesses for every modulus 1 to 251. -/
namespace SawtoothFixedCutoff

def pseudosquare : Nat := 6384991873059836689

def commonRoot : Nat :=
  660013846979047425585162483308263748517393711006496060619218284475822246258090566972425034991291016892671383

def passes (n u : Nat) : Prop :=
  ∀ i : Fin 251, ∃ r : Nat, (u^2-n) % (i.val+1) = r^2 % (i.val+1)

theorem nonsquare : ¬∃ s : Nat, s^2 = pseudosquare := by
  rintro ⟨s, eq⟩
  have bounds : 2526854145^2 < pseudosquare ∧ pseudosquare < 2526854146^2 := by decide
  by_cases h : s ≤ 2526854145
  · have le := Nat.pow_le_pow_left h 2
    omega
  · have h' : 2526854146 ≤ s := by omega
    have le := Nat.pow_le_pow_left h' 2
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem commonSquare (i : Fin 251) :
    pseudosquare % (i.val+1) = commonRoot^2 % (i.val+1) := by
  revert i
  decide

set_option maxRecDepth 8192 in
theorem rejectedAt257 (r : Fin 257) : pseudosquare % 257 ≠ r.val^2 % 257 := by
  revert r
  decide

private theorem passes_of_square (n u r : Nat) (eq : u^2-n = r^2) : passes n u := by
  intro i
  exact ⟨r, congrArg (fun z : Nat => z % (i.val+1)) eq⟩

private theorem passes_of_pseudosquare (n u : Nat) (eq : u^2-n = pseudosquare) :
    passes n u := by
  intro i
  exact ⟨commonRoot, (congrArg (fun z : Nat => z % (i.val+1)) eq).trans (commonSquare i)⟩

/-- Squared endpoint inequalities certify the exact inclusive balanced window. -/
def endpoints (n lo mid hi : Nat) : Prop :=
  (lo-1)^2 < n ∧ n ≤ lo^2 ∧ 8*hi^2 ≤ 9*n ∧ 9*n < 8*(hi+1)^2 ∧ mid = (lo+hi)/2

def opposite (n lo mid hi left right : Nat) : Prop :=
  endpoints n lo mid hi ∧ lo ≤ left ∧ left ≤ mid ∧ mid < right ∧ right ≤ hi ∧
  passes n left ∧ passes n right

def fixture (bits q p n u : Nat) : Prop :=
  q < p ∧ p ≤ 2*q ∧ q*p = n ∧ 2^(bits-1) ≤ n ∧ n < 2^bits ∧ p+q = 2*u

theorem fixture66 : fixture 66 7400001703 8217336437 60808303627923952211 7808669070 := by
  unfold fixture
  decide

theorem fixture108 : fixture 108 12429934971582673 23752234280395139
    295238727535108343559366645826547 18091084625988906 := by
  unfold fixture
  decide

theorem obstruction66 :
    opposite 60808303627923952211 7797967917 8034480953 8270993989 7808669070 8197151670 := by
  refine ⟨?_, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · unfold endpoints
    decide
  · exact passes_of_square _ _ ((8217336437-7400001703)/2) (by decide)
  · exact passes_of_pseudosquare _ _ (by decide)

theorem obstruction108 :
    opposite 295238727535108343559366645826547 17182512259128709 17703659331752524
      18224806404376340 17182512259128894 18091084625988906 := by
  refine ⟨?_, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · unfold endpoints
    decide
  · exact passes_of_pseudosquare _ _ (by decide)
  · exact passes_of_square _ _ ((23752234280395139-12429934971582673)/2) (by decide)

end SawtoothFixedCutoff
