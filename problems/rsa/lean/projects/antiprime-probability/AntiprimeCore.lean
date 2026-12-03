import Std

/-!
# Exact splitting in cyclic exponent coordinates

For cyclic groups of orders 2u and 4u, represent the initial points by
generator exponents i and j. A component is the identity after powering by
m precisely when its group order divides m times its generator exponent.
The public exponent is 2uv, with u and v odd, so the dyadic checks occur
at uv and 2uv. The lemmas below actually only need u positive and v odd.
All counts enumerate genuine generator indices with List.range.
-/
namespace Antiprime.Cyclic

def asymmetric (left right : Prop) : Prop :=
  (left ∧ ¬right) ∨ (¬left ∧ right)

def ladderWins (u v i j : Nat) : Prop :=
  asymmetric (2*u ∣ (u*v)*i) (4*u ∣ (u*v)*j) ∨
  asymmetric (2*u ∣ (2*u*v)*i) (4*u ∣ (2*u*v)*j)

instance (u v i j : Nat) : Decidable (ladderWins u v i j) := by
  unfold ladderWins asymmetric
  infer_instance

private theorem oddMulTwo (v n : Nat) (hv : v % 2 = 1) :
    (2 ∣ v*n) ↔ n%2 = 0 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, hv, Nat.one_mul, Nat.mod_mod]

private theorem oddMulFour (v n : Nat) (hv : v % 2 = 1) :
    (4 ∣ v*n) ↔ n%4 = 0 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod]
  have choices : v%4 = 1 ∨ v%4 = 3 := by omega
  rcases choices with h | h <;> rw [h] <;> omega

/-- Classification of every actual pair of generator exponents. -/
theorem wins_iff (u v i j : Nat) (hu : 0 < u) (hv : v%2 = 1) :
    ladderWins u v i j ↔ j%4 ≠ 2*(i%2) := by
  have preLeft : (2*u ∣ (u*v)*i) ↔ i%2 = 0 := by
    rw [Nat.mul_comm 2 u, Nat.mul_assoc, Nat.mul_dvd_mul_iff_left hu, oddMulTwo v i hv]
  have preRight : (4*u ∣ (u*v)*j) ↔ j%4 = 0 := by
    rw [Nat.mul_comm 4 u, Nat.mul_assoc, Nat.mul_dvd_mul_iff_left hu, oddMulFour v j hv]
  have postLeft : 2*u ∣ (2*u*v)*i := by
    exact ⟨v*i, Nat.mul_assoc _ _ _⟩
  have postRight : (4*u ∣ (2*u*v)*j) ↔ j%2 = 0 := by
    have h2u : 0 < 2*u := by omega
    have h4 : 4*u = (2*u)*2 := by omega
    rw [h4, Nat.mul_assoc (2*u) v j, Nat.mul_dvd_mul_iff_left h2u, oddMulTwo v j hv]
  unfold ladderWins asymmetric
  rw [preLeft, preRight, postRight]
  simp only [postLeft, true_and, not_true_eq_false, false_and, or_false]
  omega

private theorem residue_block (b i : Nat) :
    [4*b,4*b+1,4*b+2,4*b+3].countP (fun j => decide (j%4 ≠ 2*(i%2))) = 3 := by
  have hi : i%2 = 0 ∨ i%2 = 1 := by omega
  have h0 : 4*b%4=0 := by omega
  have h1 : (4*b+1)%4=1 := by omega
  have h2 : (4*b+2)%4=2 := by omega
  have h3 : (4*b+3)%4=3 := by omega
  rcases hi with hi|hi <;> simp [hi, h0, h1, h2, h3]

private theorem residue_count (blocks i : Nat) :
    (List.range (4*blocks)).countP (fun j => decide (j%4 ≠ 2*(i%2))) = 3*blocks := by
  induction blocks with
  | zero => rfl
  | succ b ih =>
    rw [Nat.mul_succ, List.range_add, List.countP_append, ih]
    have hb : (List.range 4).map (fun x => 4*b+x) = [4*b,4*b+1,4*b+2,4*b+3] := by
      simp [List.range_succ]
    rw [hb, residue_block b i]
    omega

/-- For *each fixed left point*, exactly 3u of all 4u right points split. -/
theorem winning_right_points (u v i : Nat) (hu : 0 < u) (hv : v%2 = 1) :
    (List.range (4*u)).countP (fun j => decide (ladderWins u v i j)) = 3*u := by
  simp only [wins_iff u v i _ hu hv]
  exact residue_count u i

/-- Cardinality summed over both independent, uniformly indexed cyclic groups. -/
def wins (u v : Nat) : Nat :=
  ((List.range (2*u)).map fun i =>
    (List.range (4*u)).countP fun j => decide (ladderWins u v i j)).sum

private theorem sumConstant (n c : Nat) :
    ((List.range n).map (fun _ => c)).sum = n*c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Nat.succ_mul]
    simp

theorem total_wins (u v : Nat) (hu : 0 < u) (hv : v%2 = 1) :
    wins u v = (2*u)*(3*u) := by
  unfold wins
  simp only [winning_right_points u v _ hu hv]
  exact sumConstant (2*u) (3*u)

/-- Exact probability written as an equality of integer counts. -/
theorem three_quarters (u v : Nat) (hu : 0 < u) (hv : v%2 = 1) :
    4 * wins u v = 3 * ((2*u)*(4*u)) := by
  rw [total_wins u v hu hv]
  ac_rfl

end Antiprime.Cyclic

namespace Antiprime.CoreBounds

/-- The number of pairs with equal order in the dyadic kernels.
At order 2^(e+1), there are 2^e choices on each side. -/
def ties : Nat → Nat
  | 0 => 1
  | e+1 => ties e + 4^e

theorem tie_count (e : Nat) : 3 * ties e = 4^e + 2 := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [ties, Nat.pow_succ, Nat.mul_add, ih]
    omega

/-- h is half the width. The smaller reduced local order fits the public budget. -/
theorem width_budget {p q m g h : Nat} (hh : 0 < h) (hpq : q ≤ p)
    (hw : p*q < 2^(2*h)) (hm : m ≤ q+1) (hg : 2 ≤ g) :
    m/g ≤ 2^(h-1) := by
  have hq : q < 2^h := by
    apply Classical.byContradiction
    intro hb
    have hu : 2^h ≤ q := by omega
    have h1 := Nat.mul_le_mul hu hu
    have h2 := Nat.mul_le_mul_right q hpq
    rw [show 2*h=h+h by omega, Nat.pow_add] at hw
    omega
  have hh' : h-1+1=h := by omega
  have double : (2:Nat)^h = 2^(h-1)*2 := by
    calc
      2^h = 2^(h-1+1) := congrArg (fun j : Nat => (2:Nat)^j) hh'.symm
      _ = _ := Nat.pow_succ _ _
  calc
    m/g ≤ m/2 := Nat.div_le_div_left hg (by decide)
    _ ≤ 2^(h-1) := by omega

/-- In the covered residual model at most one half of all inputs miss. -/
theorem covered_half {e a : Nat} (he : 1 ≤ e) (ha : 1 ≤ a) :
    2*ties e ≤ a*4^e := by
  have ht := tie_count e
  have hpow : 4 ≤ 4^e := Nat.pow_le_pow_right (by decide : 0<4) he
  have hm := Nat.mul_le_mul_right (4^e) ha
  omega

theorem covered_quarter {e a : Nat} (he : 1 ≤ e) (ha : 2 ≤ a) :
    4*ties e ≤ a*4^e := by
  have ht := tie_count e
  have hpow : 4 ≤ 4^e := Nat.pow_le_pow_right (by decide : 0<4) he
  have hm := Nat.mul_le_mul_right (4^e) ha
  omega

theorem two_independent {miss total : Nat} (h : 2*miss ≤ total) :
    4*(miss*miss) ≤ total*total := by
  have h2 := Nat.mul_le_mul h h
  calc
    4*(miss*miss) = (2*2)*(miss*miss) := rfl
    _ = (2*miss)*(2*miss) := by ac_rfl
    _ ≤ _ := h2

theorem equal_signed_orders {p q mp mq : Nat} (hpq : q<p)
    (h1 : mp+1=p ∨ mp=p+1) (h2 : mq+1=q ∨ mq=q+1) (eq : mp=mq) :
    p=q+2 := by omega

end Antiprime.CoreBounds
