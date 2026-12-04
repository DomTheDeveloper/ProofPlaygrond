import Init

/-!
# Four signed projections of two local group sizes
Dom the Developer

The positive sign designates the size r−1; the negative sign designates r+1.
This file is entirely arithmetic. Any application to groups must supply the
local groups, the selected signs and the divisibility of the projected periods.
-/
namespace SignedProjection

inductive Sign where
  | pos
  | neg
  deriving DecidableEq, Repr

/-- The two alternatives for r−ε. -/
def size : Sign → Nat → Nat
  | .pos, r => r-1
  | .neg, r => r+1

/-- N−εη uses the predecessor for equal signs and the successor for mixed signs. -/
def exponent : Sign → Sign → Nat → Nat
  | .pos, .pos, n | .neg, .neg, n => n-1
  | .pos, .neg, n | .neg, .pos, n => n+1

private theorem exponent_swap (s t : Sign) (n : Nat) : exponent s t n = exponent t s n := by
  cases s <;> cases t <;> rfl

private theorem size_pos {r : Nat} (h : 1<r) (s : Sign) : 0<size s r := by
  cases s <;> simp only [size] <;> omega

/-- If A+B is a multiple of m, reduction modulo m interchanges A and −B. -/
private theorem gcd_sum_multiple {m A B : Nat} (h : m ∣ A+B) :
    Nat.gcd A m = Nat.gcd m B := by
  apply Nat.dvd_antisymm
  · have hd := Nat.dvd_trans (Nat.gcd_dvd_right A m) h
    have hB : Nat.gcd A m ∣ B := by
      simpa using Nat.dvd_sub hd (Nat.gcd_dvd_left A m)
    exact Nat.dvd_gcd (Nat.gcd_dvd_right A m) hB
  · have hd := Nat.dvd_trans (Nat.gcd_dvd_left m B) h
    have hA : Nat.gcd m B ∣ A := by
      simpa using Nat.dvd_sub hd (Nat.gcd_dvd_right m B)
    exact Nat.dvd_gcd hA (Nat.gcd_dvd_left m B)

private theorem left_gcd {p q : Nat} (hp : 1<p) (hq : 1<q) (s t : Sign) :
    Nat.gcd (exponent s t (p*q)) (size s p) = Nat.gcd (size s p) (size t q) := by
  cases s with
  | pos =>
    cases p with
    | zero => omega
    | succ a =>
      cases t with
      | pos =>
        change Nat.gcd ((a+1)*q-1) a = Nat.gcd a (q-1)
        have e : (a+1)*q-1 = (q-1)+q*a := by
          rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm q a]
          omega
        rw [e,Nat.gcd_add_mul_right_left,Nat.gcd_comm]
      | neg =>
        change Nat.gcd ((a+1)*q+1) a = Nat.gcd a (q+1)
        have e : (a+1)*q+1 = (q+1)+q*a := by
          rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm q a]
          omega
        rw [e,Nat.gcd_add_mul_right_left,Nat.gcd_comm]
  | neg =>
    cases t with
    | pos =>
      change Nat.gcd (p*q+1) (p+1) = Nat.gcd (p+1) (q-1)
      apply gcd_sum_multiple
      refine ⟨q,?_⟩
      rw [Nat.add_mul,Nat.one_mul]
      omega
    | neg =>
      change Nat.gcd (p*q-1) (p+1) = Nat.gcd (p+1) (q+1)
      apply gcd_sum_multiple
      refine ⟨q,?_⟩
      have positive := Nat.mul_pos (by omega : 0<p) (by omega : 0<q)
      rw [Nat.add_mul,Nat.one_mul]
      omega

/-- Both local gcds with the public exponent equal the mutual gcd of the local sizes.
Quantification over both signs covers all four cases, including mixed signs. -/
theorem four_gcds {p q : Nat} (hp : 1<p) (hq : 1<q) (s t : Sign) :
    Nat.gcd (exponent s t (p*q)) (size s p) = Nat.gcd (size s p) (size t q) ∧
    Nat.gcd (exponent s t (p*q)) (size t q) = Nat.gcd (size s p) (size t q) := by
  refine ⟨left_gcd hp hq s t,?_⟩
  calc
    _ = Nat.gcd (exponent t s (q*p)) (size t q) := by rw [exponent_swap s t,Nat.mul_comm p q]
    _ = Nat.gcd (size t q) (size s p) := left_gcd hq hp t s
    _ = _ := Nat.gcd_comm _ _

/-- The image sizes are coprime. Equal starting sizes are allowed. -/
theorem reduced_coprime {p q : Nat} (hp : 1<p) (hq : 1<q) (s t : Sign) :
    Nat.Coprime ((size s p)/Nat.gcd (exponent s t (p*q)) (size s p))
      ((size t q)/Nat.gcd (exponent s t (p*q)) (size t q)) := by
  obtain ⟨h₁,h₂⟩ := four_gcds hp hq s t
  rw [h₁,h₂]
  exact Nat.gcd_div_gcd_div_gcd_of_pos_left (size_pos hp s)

/-- Any periods dividing the projected local sizes are themselves coprime. -/
theorem periods_coprime {p q d e : Nat} (hp : 1<p) (hq : 1<q) (s t : Sign)
    (hd : d ∣ (size s p)/Nat.gcd (exponent s t (p*q)) (size s p))
    (he : e ∣ (size t q)/Nat.gcd (exponent s t (p*q)) (size t q)) :
    Nat.Coprime d e := by
  have h := reduced_coprime hp hq s t
  have divides := Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left d e) hd)
    (Nat.dvd_trans (Nat.gcd_dvd_right d e) he)
  change Nat.gcd _ _ = 1 at h
  rw [h] at divides
  exact Nat.dvd_one.mp divides

/-- A common period at the two local projections must be the identity period. -/
theorem equal_periods_only_one {p q d e : Nat} (hp : 1<p) (hq : 1<q) (s t : Sign)
    (hd : d ∣ (size s p)/Nat.gcd (exponent s t (p*q)) (size s p))
    (he : e ∣ (size t q)/Nat.gcd (exponent s t (p*q)) (size t q))
    (equal : d=e) : d=1 ∧ e=1 := by
  subst e
  have h := periods_coprime hp hq s t hd he
  change Nat.gcd d d = 1 at h
  rw [Nat.gcd_self] at h
  exact ⟨h,h⟩

end SignedProjection
