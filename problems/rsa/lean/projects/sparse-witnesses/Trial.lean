import OrderSearch

namespace Trial
open OrderSearch

/-- Scan increasing candidates, stopping as soon as their square exceeds n. -/
def findFactor (n d : Nat) : Nat → Nat
  | 0 => n
  | fuel+1 =>
    if n < d*d then n
    else if n%d=0 then d else findFactor n (d+1) fuel

private def First (n p : Nat) :=
  2 ≤ p ∧ p ∣ n ∧ ∀ j, 2 ≤ j → j < p → ¬j ∣ n

private theorem find_first (n d fuel : Nat) (hn : 2 ≤ n) (hd : 2 ≤ d)
    (room : n ≤ d+fuel) (skip : ∀ j, 2 ≤ j → j < d → ¬j ∣ n) :
    First n (findFactor n d fuel) := by
  induction fuel generalizing d with
  | zero =>
    change First n n
    exact ⟨hn, Nat.dvd_refl _, fun j hlo hhi => skip j hlo (by omega)⟩
  | succ fuel ih =>
    by_cases over : n < d*d
    · rw [findFactor, if_pos over]
      refine ⟨hn,Nat.dvd_refl _,?_⟩
      intro j large proper divisor
      have after : d ≤ j := by
        by_cases small : j < d
        · exact False.elim (skip j large small divisor)
        · omega
      obtain ⟨k,form⟩ := divisor
      have kbig : 2 ≤ k := by
        by_cases z : k=0
        · simp [z] at form; omega
        · by_cases one : k=1
          · simp [one] at form; omega
          · omega
      have kd : k ∣ n := ⟨j, by rw [form, Nat.mul_comm]⟩
      have right : d ≤ k := by
        by_cases small : k < d
        · exact False.elim (skip k kbig small kd)
        · omega
      have lower := Nat.mul_le_mul after right
      omega
    · rw [findFactor, if_neg over]
      by_cases divides : n%d=0
      · rw [if_pos divides]
        exact ⟨hd, Nat.dvd_of_mod_eq_zero divides, skip⟩
      · rw [if_neg divides]
        apply ih (d+1) (by omega) (by omega)
        intro j hlo hhi
        by_cases eq : j=d
        · subst j; exact fun yes => divides (Nat.mod_eq_zero_of_dvd yes)
        · exact skip j hlo (by omega)

def leastFactor (n : Nat) := findFactor n 2 (n-2)

private theorem least_first {n : Nat} (hn : 2 ≤ n) : First n (leastFactor n) :=
  find_first n 2 (n-2) hn (by decide) (by omega) (by omega)

theorem least_prime {n : Nat} (hn : 2 ≤ n) : Prime (leastFactor n) := by
  obtain ⟨hp,divisor,first⟩ := least_first hn
  refine ⟨hp,?_⟩
  intro j divides
  have upper := Nat.le_of_dvd (by omega : 0 < leastFactor n) divides
  by_cases zero : j=0
  · simp [zero] at divides; omega
  by_cases proper : 2 ≤ j ∧ j < leastFactor n
  · exact False.elim (first j proper.1 proper.2 (Nat.dvd_trans divides divisor))
  · omega

def factors (n : Nat) : List Nat :=
  if _large : 2 ≤ n then
    let p := leastFactor n
    p :: factors (n / p)
  else []
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (least_prime _large).1

def product : List Nat → Nat
  | [] => 1
  | p :: tail => p * product tail

theorem factors_correct (n : Nat) (pos : 0 < n) :
    product (factors n) = n ∧ ∀ p ∈ factors n, Prime p := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases large : 2 ≤ n
    · have prime := least_prime large
      have divisor := (least_first large).2.1
      have bound := Nat.le_of_dvd pos divisor
      have smaller := Nat.div_lt_self pos prime.1
      have rec := ih _ smaller (Nat.div_pos bound (by have := prime.1; omega))
      rw [factors, dif_pos large]
      refine ⟨?_,?_⟩
      · rw [product, rec.1, Nat.mul_div_cancel' divisor]
      · intro p member
        rcases List.mem_cons.mp member with eq | tail
        · rw [eq]; exact prime
        · exact rec.2 p tail
    · have eq : n=1 := by omega
      rw [eq, factors, dif_neg (by decide : ¬2≤1)]
      exact ⟨rfl,by simp⟩

def factorInt (n : Int) : List Nat := factors n.toNat

/-- Complete factorization for every integer in the requested range. -/
theorem factorInt_correct (n : Int) (hn : 2 ≤ n) :
    (product (factorInt n) : Int) = n ∧ ∀ p ∈ factorInt n, Prime p := by
  have equiv := Int.toNat_of_nonneg (by omega : 0 ≤ n)
  have result := factors_correct n.toNat (by omega)
  exact ⟨by unfold factorInt; rw [result.1, equiv],result.2⟩

end Trial
#print axioms Trial.factorInt_correct
