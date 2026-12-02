import Std

/-! Prefix counts and local square lifting over the integers. A congruence
is expressed by an explicit divisibility witness. No primality or lifting
hypothesis is hidden in the induction. -/
namespace RSA.ToothMidpoint

def jump (N d : Nat) := N/d - (N-1)/d
def prefixOn (N : Nat) (ds : List Nat) := (ds.map (jump N)).sum

theorem jump_iff (n d : Nat) : jump (n+1) d = if d ∣ n+1 then 1 else 0 := by
  simp only [jump, Nat.add_sub_cancel, Nat.succ_div]
  split <;> omega

theorem prefix_count (n : Nat) (ds : List Nat) :
    prefixOn (n+1) ds = (ds.filter (fun d => decide (d ∣ n+1))).length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    by_cases h : d ∣ n+1 <;>
      simp [prefixOn, jump_iff, h, prefixOn] at ih ⊢ <;> omega

/-- Squaring the cut for the smaller factor. T is the level in half-sum coordinates. -/
theorem threshold_square (p q T : Int) (hp : 0 < p) :
    p+q ≤ 2*T ↔ (T-p)^2 ≤ T^2-p*q := by
  constructor
  · intro h
    have h' := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hp)
    grind
  · intro h
    by_cases good : p+q ≤ 2*T
    · exact good
    · have h' : 2*T < p+q := by omega
      have he := Int.mul_lt_mul_of_pos_left h' hp
      grind

/-- Integer certificate for an exact square, valid in every modulus. -/
def squareAt (D modulus : Int) : Prop := ∃ root : Int, modulus ∣ root^2-D
def squareAtAllPowers (D r : Int) : Prop := ∀ k : Nat, squareAt D (r^k)

theorem true_square_passes (d r : Int) : squareAtAllPowers (d^2) r := by
  intro k
  exact ⟨d, 0, by simp⟩

/-- Lift a unit square using an explicit inverse of the derivative 2y.
Works for any integer base with the given inverse. -/
theorem unit_lift (D r y s c z : Int)
    (hy : y*y = D+r*c) (hs : 2*y*s = 1+r*z) : squareAtAllPowers D r := by
  have levels : ∀ k : Nat, ∃ Y C Z : Int,
      Y*Y = D + r^(k+1)*C ∧ 2*Y*s = 1+r*Z := by
    intro k
    induction k with
    | zero => exact ⟨y,c,z, by simpa [Int.pow_succ] using hy, hs⟩
    | succ k ih =>
      obtain ⟨Y,C,Z,hY,hZ⟩ := ih
      refine ⟨Y-r^(k+1)*C*s, -C*Z+r^k*C^2*s^2, Z-2*r^k*C*s^2, ?_, ?_⟩
      · have hz' := congrArg (fun x : Int => r^(k+1)*C*x) hZ
        simp only [Int.pow_succ] at hY hz' ⊢
        grind
      · simp only [Int.pow_succ]
        grind
  intro k
  cases k with
  | zero => exact ⟨0, -D, by simp⟩
  | succ k =>
    obtain ⟨Y,C,Z,hY,_⟩ := levels k
    exact ⟨Y,C, by grind⟩

theorem unit_certificate {D r y s : Int}
    (h : r ∣ y*y-D) (inv : r ∣ 2*y*s-1) : squareAtAllPowers D r := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨z,hz⟩ := inv
  exact unit_lift D r y s c z (by omega) (by omega)

/-- The map x ↦ x+2x² has odd derivative. It realizes every prescribed
right-hand side modulo every power of two. -/
theorem two_lift (v : Int) : squareAtAllPowers (4+32*v) 2 := by
  have levels : ∀ k : Nat, ∃ x c : Int, x+2*x*x-v = 2^k*c := by
    intro k
    induction k with
    | zero => exact ⟨0, -v, by simp⟩
    | succ k ih =>
      obtain ⟨x,c,h⟩ := ih
      refine ⟨x-2^k*c, -2*x*c+2^k*c^2, ?_⟩
      simp only [Int.pow_succ]
      grind
  intro k
  obtain ⟨x,c,h⟩ := levels k
  refine ⟨2*(1+4*x),32*c,?_⟩
  have e := congrArg (fun t : Int => 32*t) h
  grind

theorem signs_mod_sixteen (t u : Int) :
    squareAtAllPowers ((16*t+3)^2-(32*u+5)) 2 ∧
    squareAtAllPowers ((16*t-3)^2-(32*u+5)) 2 := by
  have h₁ : (16*t+3)^2-(32*u+5) = 4+32*(8*t^2+3*t-u) := by grind
  have h₂ : (16*t-3)^2-(32*u+5) = 4+32*(8*t^2-3*t-u) := by grind
  rw [h₁,h₂]
  exact ⟨two_lift _,two_lift _⟩

def twoFilter (m : Nat) := (List.range 32).any (fun y => (m*m)%32 == (5+y*y)%32)
theorem two_table : (List.range 32).all (fun m =>
    twoFilter m == (m%16 == 3 || m%16 == 13)) = true := by decide

/-- The contribution of an arithmetic progression to a translated interval
differs from its length divided by its modulus by less than one. -/
theorem progression_error (a L m : Nat) (hm : 0 < m) :
    m*((a+L)/m) + (a+L)%m = L + m*(a/m) + a%m ∧
    a%m < m ∧ (a+L)%m < m := by
  have h₁ := Nat.mod_add_div a m
  have h₂ := Nat.mod_add_div (a+L) m
  exact ⟨by omega,Nat.mod_lt _ hm,Nat.mod_lt _ hm⟩

theorem class_hits_block (a r m : Nat) (hm : 0 < m) (hr : r < m) :
    ∃ x, a ≤ x ∧ x < a+m ∧ x%m = r := by
  have h := Nat.mod_add_div a m
  have ha := Nat.mod_lt a hm
  by_cases hle : a%m ≤ r
  · refine ⟨m*(a/m)+r, by omega, by omega, ?_⟩
    simp [Nat.add_mod, Nat.mod_eq_of_lt hr]
  · refine ⟨m*((a/m)+1)+r, ?_, ?_, ?_⟩
    · rw [Nat.mul_add, Nat.mul_one]; omega
    · rw [Nat.mul_add, Nat.mul_one]; omega
    · simp [Nat.add_mod, Nat.mod_eq_of_lt hr]

end RSA.ToothMidpoint
