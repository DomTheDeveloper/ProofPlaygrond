import WeightBarrier

namespace SparseWitness
open OrderSearch

/-- Reduction modulo a Mersenne number does not increase binary weight. -/
theorem weight_mod_mersenne (d x : Nat) (hd : 0 < d) :
    weight (x % (2^d - 1)) ≤ weight x := by
  let A := 2^d
  let S := A - 1
  have size : 1 < A := Nat.one_lt_two_pow (by omega)
  have hA : S + 1 = A := by dsimp [S]; omega
  change weight (x % S) ≤ weight x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases small : x < A
    · by_cases equal : x = S
      · simp [equal]
      · rw [Nat.mod_eq_of_lt (by omega : x < S)]; exact Nat.le_refl _
    · let hi := x / A
      let lo := x % A
      have bound : lo < A := Nat.mod_lt _ (by omega)
      have split : A*hi + lo = x := Nat.div_add_mod _ _
      have hpos : 0 < hi := Nat.div_pos (by omega) (by omega)
      have form : x = S*hi + (hi+lo) := by
        rw [←split, ←hA, Nat.add_mul, Nat.one_mul]; omega
      have strict := Nat.mul_pos (show 0 < S by omega) hpos
      have shrink := ih (hi+lo) (by omega)
      have folded : x % S = (hi+lo) % S := by
        rw [form, Nat.mul_add_mod_self_left]
      calc
        weight (x % S) = weight ((hi+lo) % S) := by rw [folded]
        _ ≤ weight (hi+lo) := shrink
        _ ≤ weight hi + weight lo := weight_add _ _
        _ = weight x := by rw [←split, weight_append d hi lo bound]

/-- The base-four word with h digits, all one. -/
def onesFour : Nat → Nat
  | 0 => 0
  | h+1 => 4 * onesFour h + 1

theorem onesFour_power (h : Nat) : 3 * onesFour h + 1 = 2^(2*h) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [show 2*(h+1)=2*h+2 by omega, Nat.pow_add, ←ih, onesFour]
    omega

/-- The low digit of the difference, including a borrow from below, is
1, 2 or 3. In each base-four column at least one operand has a nonzero bit. -/
private theorem block_bound (h p q c carry : Nat) (hc : c=1 ∨ c=2)
    (hb : carry ≤ 1) (form : p = q + c*onesFour h + carry) :
    h ≤ weight p + weight q := by
  induction h generalizing p q carry with
  | zero => omega
  | succ h ih =>
    rw [onesFour, Nat.mul_add, Nat.mul_one] at form
    have reorder : c*(4*onesFour h)=4*(c*onesFour h) := by ac_rfl
    rw [reorder] at form
    let inc := (q%4 + c + carry) / 4
    have digitQ : q%4 < 4 := Nat.mod_lt _ (by decide)
    have newcarry : inc ≤ 1 := by dsimp [inc]; omega
    have next : p/4 = q/4 + c*onesFour h + inc := by dsimp [inc]; omega
    have lower := ih (p/4) (q/4) inc newcarry next
    have digits : p%4 ≠ 0 ∨ q%4 ≠ 0 := by omega
    have lowpos (x : Nat) (hx : x%4 ≠ 0) : 0 < weight (x%4) := by
      have ways : x%4=1 ∨ x%4=2 ∨ x%4=3 := by omega
      rcases ways with w | w | w
      · rw [w, weight_one]; decide
      · rw [w, show weight 2 = weight 1 from weight_double 1, weight_one]; decide
      · have value : weight 3 = weight 1 + 1 := weight_bits (u:=1) (v:=1) (by decide)
        rw [w, value, weight_one]; decide
    have one : 0 < weight (p%4) + weight (q%4) := by
      rcases digits with w | w
      · have := lowpos p w; omega
      · have := lowpos q w; omega
    have bits (x : Nat) : weight x = weight (x/4) + weight (x%4) := by
      calc
        _ = weight (4*(x/4) + x%4) := by rw [Nat.div_add_mod]
        _ = _ := weight_append 2 _ _ (Nat.mod_lt _ (by decide))
    rw [bits p, bits q]
    omega

/-- Nonzero multiples of R modulo 3R have just two possible residues. -/
private theorem separating_residues {R e : Nat} (hit : Separates R (3*R) e) :
    e % (3*R) = R ∨ e % (3*R) = 2*R := by
  have hdiv : R ∣ 3*R := Nat.dvd_mul_left _ _
  rcases hit with ⟨⟨j,form⟩,no⟩ | ⟨yes,no⟩
  · have neq : e % (3*R) ≠ 0 := fun h => no (Nat.dvd_of_mod_eq_zero h)
    rw [form, Nat.mul_comm 3 R, Nat.mul_mod_mul_left] at neq ⊢
    have alts : j%3=1 ∨ j%3=2 := by
      by_cases z : j%3=0
      · simp [z] at neq
      · omega
    rcases alts with w | w <;> simp [w, Nat.mul_comm]
  · exact False.elim (no (Nat.dvd_trans hdiv yes))

/-- Sum of one (unsigned) binary power for each position in the list. -/
def sumPowers : List Nat → Nat
  | [] => 0
  | i :: indices => 2^i + sumPowers indices

private theorem weight_sumPowers (indices : List Nat) :
    weight (sumPowers indices) ≤ indices.length := by
  induction indices with
  | nil => simp [sumPowers]
  | cons i indices ih =>
    have w : weight (2^i) = 1 := by
      simpa only [Nat.mul_one, Nat.add_zero, weight_one, weight_zero]
        using weight_append i 1 0 (Nat.two_pow_pos i)
    have := weight_add (2^i) (sumPowers indices)
    rw [w] at this
    simp only [sumPowers, List.length_cons]
    omega

/-- At least h signed binary powers in every expression for any separating
exponent. Positive and negative positions may repeat and have no size limit. -/
theorem signed_weight_lower (h e : Nat) (hh : 0<h)
    (hit : Separates (onesFour h) (3*onesFour h) e)
    (pos neg : List Nat) (repr : sumPowers pos = sumPowers neg + e) :
    h ≤ pos.length + neg.length := by
  let R := onesFour h
  let S := 3*R
  let p := sumPowers pos % S
  let q := sumPowers neg % S
  have power := onesFour_power h
  have big := Nat.one_lt_two_pow (n:=2*h) (by omega)
  have rp : 0<R := by dsimp [R]; omega
  have sp : 0<S := by dsimp [S]; omega
  have shape : 2^(2*h)-1 = S := by dsimp [R,S]; omega
  have hp : p < S := Nat.mod_lt _ sp
  have hq : q < S := Nat.mod_lt _ sp
  have eq : p = (q + e%S) % S := by
    change sumPowers pos % S = (sumPowers neg % S + e % S) % S
    rw [←Nat.add_mod, repr]
  have alts := separating_residues hit
  change e%S = R ∨ e%S = 2*R at alts
  have diffs : p=q+R ∨ p=q+2*R ∨ q=p+R ∨ q=p+2*R := by
    rcases alts with one | two
    · rw [one] at eq
      by_cases small : q+R < S
      · rw [Nat.mod_eq_of_lt small] at eq; exact Or.inl eq
      · rw [Nat.mod_eq_sub_mod (by omega : S ≤ q+R),
              Nat.mod_eq_of_lt (by dsimp [S] at *; omega : q+R-S < S)] at eq
        dsimp [S] at eq small; omega
    · rw [two] at eq
      by_cases small : q+2*R < S
      · rw [Nat.mod_eq_of_lt small] at eq; exact Or.inr (Or.inl eq)
      · rw [Nat.mod_eq_sub_mod (by omega : S ≤ q+2*R),
              Nat.mod_eq_of_lt (by dsimp [S] at *; omega : q+2*R-S < S)] at eq
        dsimp [S] at eq small; omega
  have enough (a b : Nat) (form : a=b+R ∨ a=b+2*R) : h ≤ weight a + weight b := by
    rcases form with one | two
    · exact block_bound h a b 1 0 (Or.inl rfl) (by decide) (by simpa [R] using one)
    · exact block_bound h a b 2 0 (Or.inr rfl) (by decide) (by simpa [R] using two)
  have lo : h ≤ weight p + weight q := by
    rcases diffs with w | w | w | w
    · exact enough p q (Or.inl w)
    · exact enough p q (Or.inr w)
    · rw [Nat.add_comm]; exact enough q p (Or.inl w)
    · rw [Nat.add_comm]; exact enough q p (Or.inr w)
  have wp := weight_mod_mersenne (2*h) (sumPowers pos) (by omega)
  have wq := weight_mod_mersenne (2*h) (sumPowers neg) (by omega)
  rw [shape] at wp wq
  have lpos := weight_sumPowers pos
  have lneg := weight_sumPowers neg
  dsimp [p,q] at lo
  omega

/-- The exponent R itself attains the lower bound with h positive terms. -/
theorem signed_weight_attained (h : Nat) (hh : 0<h) :
    Separates (onesFour h) (3*onesFour h) (onesFour h) ∧
    ∃ pos : List Nat, pos.length = h ∧ sumPowers pos = onesFour h := by
  have nonzero : 0 < onesFour h := by
    have := onesFour_power h
    have := Nat.one_lt_two_pow (n:=2*h) (by omega)
    omega
  refine ⟨Or.inl ⟨Nat.dvd_refl _,fun dvd => ?_⟩,?_⟩
  · have := Nat.le_of_dvd nonzero dvd; omega
  · clear hh nonzero
    induction h with
    | zero => exact ⟨[],rfl,rfl⟩
    | succ h ih =>
      obtain ⟨l,len,val⟩ := ih
      refine ⟨2*h :: l,by simp [len],?_⟩
      simp only [sumPowers, val, ←onesFour_power, onesFour]
      omega

end SparseWitness
#print axioms SparseWitness.signed_weight_lower
#print axioms SparseWitness.signed_weight_attained
