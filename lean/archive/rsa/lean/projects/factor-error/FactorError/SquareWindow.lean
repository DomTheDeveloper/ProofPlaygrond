import FactorError.Cases

namespace FactorError.SquareWindow
open Cases
set_option maxRecDepth 24000
set_option maxHeartbeats 0

def flagBits (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 => flagBits f k ||| (if f k then 2^k else 0)

theorem flag_sound {f : ℕ→Bool} {i : ℕ} (fi : f i=true) (k : ℕ) (ik : i<k) :
    (flagBits f k).testBit i=true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [flagBits,Nat.testBit_or,Bool.or_eq_true]
    by_cases e : i=k
    · right; subst i; simp [fi,Nat.testBit_two_pow_self]
    · exact Or.inl (ih (by omega))

def repeatBits (seed period : ℕ) : ℕ → ℕ
  | 0 => seed
  | e+1 =>
    let v := repeatBits seed period e
    v ||| (v <<< (period*2^e))

theorem repeat_sound (seed period e i : ℕ) (hi : i<period*2^e)
    (bit : seed.testBit (i%period)=true) : (repeatBits seed period e).testBit i=true := by
  induction e generalizing i with
  | zero => simp only [pow_zero,mul_one] at hi; simpa [repeatBits,Nat.mod_eq_of_lt hi] using bit
  | succ e ih =>
    rw [repeatBits,Nat.testBit_or,Bool.or_eq_true]
    by_cases l : i<period*2^e
    · exact Or.inl (ih i l bit)
    · right
      have h := le_of_not_gt l
      rw [Nat.testBit_shiftLeft]
      simp only [h,decide_true,Bool.true_and]
      have eq : (i-period*2^e)%period=i%period := by
        have t : i=(i-period*2^e)+period*2^e := by omega
        conv_rhs => rw [t,Nat.add_mul_mod_self_left]
      rw [pow_succ,←Nat.mul_assoc] at hi
      exact ih _ (by omega) (by simpa only [eq] using bit)

def admissible (N A period i : ℕ) :=
  (List.range period).any fun r => (A%period+i)^2%period == (N%period+r^2)%period

theorem admissible_of_square {N A i v period : ℕ} (s : 0<period)
    (eq : (A+i)^2=N+v^2) : admissible N A period (i%period)=true := by
  apply List.any_eq_true.mpr
  refine ⟨v%period,List.mem_range.mpr (Nat.mod_lt _ s),beq_iff_eq.mpr ?_⟩
  have h₁ := ((Nat.mod_modEq A period).add (Nat.mod_modEq i period)).pow 2
  have h₂ := (Nat.mod_modEq N period).add ((Nat.mod_modEq v period).pow 2)
  exact h₁.trans (eq ▸ h₂.symm)

def tiles (N A count : ℕ) : List (ℕ×ℕ) → ℕ
  | [] => (1 <<< count)-1
  | (m,e)::xs => repeatBits (flagBits (admissible N A m) m) m e &&& tiles N A count xs

theorem tiles_sound {N A count i v : ℕ} (inside : i<count) (sq : (A+i)^2=N+v^2)
    (xs : List (ℕ×ℕ)) (cover : ∀ me∈xs, 0<me.1 ∧ count≤me.1*2^me.2) :
    (tiles N A count xs).testBit i=true := by
  induction xs with
  | nil => simp [tiles,Nat.shiftLeft_eq,inside]
  | cons pair rest ih =>
    obtain ⟨m,e⟩ := pair
    have hm := cover (m,e) (List.mem_cons_self ..)
    rw [tiles,Nat.testBit_and,Bool.and_eq_true]
    exact ⟨repeat_sound _ m e i (inside.trans_le hm.2)
      (flag_sound (admissible_of_square hm.1 sq) m (Nat.mod_lt _ hm.1)),
      ih (fun me h => cover me (List.mem_cons_of_mem _ h))⟩

def start := (n21-1).sqrt+1
def mods : List (ℕ×ℕ) :=
  [(64,14),(63,14),(65,14),(11,17),(13,17),(17,16),(19,16),(23,16),(29,16),
   (31,15),(37,15),(41,15),(43,15),(47,15),(53,15),(59,15),(61,15),(67,14),
   (71,14),(73,14),(79,14),(83,14),(89,14),(97,14)]

private theorem complete : ∀ me∈mods, 0<me.1 ∧ 1000000≤me.1*2^me.2 := by decide +kernel
private theorem empty_window : tiles n21 start 1000000 mods = 0 := by decide +kernel

theorem first_million (k v : ℕ) (hk : k<1000000) : (start+k)^2≠n21+v^2 := by
  intro sq
  have impossible := tiles_sound hk sq mods complete
  rw [empty_window] at impossible
  simp at impossible

private theorem initial_smaller : (start-1)^2 < n21 := by decide +kernel
private theorem numerical_gap : (355*10^155)^2 + 4*n21 < 4*(start+1000000)^2 := by decide +kernel

theorem gap_bound {H v : ℕ} (eq : H^2=n21+v^2) : 355*10^155 < 2*v := by
  have start_le : start≤H := by
    by_contra! h
    have hsmall := Nat.pow_le_pow_left (show H≤start-1 by omega) 2
    have e := initial_smaller
    omega
  have after : start+1000000≤H := by
    by_contra! h
    have miss := first_million (H-start) v (by omega)
    apply miss
    rwa [Nat.add_sub_of_le start_le]
  have hh := Nat.pow_le_pow_left after 2
  have b := numerical_gap
  by_contra! h
  have bad := Nat.pow_le_pow_left h 2
  nlinarith only [hh,b,eq,bad]

end FactorError.SquareWindow
