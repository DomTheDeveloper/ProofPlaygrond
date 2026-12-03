import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

/-!
# Ordered collisions of the squaring map modulo a semiprime

By Dom the Developer.

The count includes zero, diagonal pairs, and both orders. At an odd prime
the diagonal and the negative diagonal meet only at zero. Coprime moduli
combine by the Chinese remainder theorem.
-/

namespace Research.SquareCollisionCount

abbrev Collision (R : Type*) [Monoid R] := { xy : R × R // xy.1 ^ 2 = xy.2 ^ 2 }

/-- Cardinality of the actual ordered square-collision relation. -/
def count (n : Nat) [NeZero n] : Nat := Fintype.card (Collision (ZMod n))

private def transport {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) : Collision R ≃ Collision S where
  toFun z := ⟨(e z.1.1, e z.1.2), by simpa only [map_pow] using congrArg e z.2⟩
  invFun z := ⟨(e.symm z.1.1, e.symm z.1.2), by simpa only [map_pow] using congrArg e.symm z.2⟩
  left_inv z := by apply Subtype.ext; simp
  right_inv z := by apply Subtype.ext; simp

private def split {R S : Type*} [CommRing R] [CommRing S] :
    Collision (R × S) ≃ Collision R × Collision S where
  toFun z := (⟨(z.1.1.1, z.1.2.1), congrArg Prod.fst z.2⟩,
              ⟨(z.1.1.2, z.1.2.2), congrArg Prod.snd z.2⟩)
  invFun z := ⟨((z.1.1.1, z.2.1.1), (z.1.1.2, z.2.1.2)), Prod.ext z.1.2 z.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem count_mul {m n : Nat} [NeZero m] [NeZero n] (h : m.Coprime n) :
    count (m*n) = count m * count n := by
  unfold count
  rw [← Fintype.card_prod]
  exact Fintype.card_congr ((transport (ZMod.chineseRemainder h)).trans split)

private def primeEquiv {p : Nat} [Fact p.Prime] (oddp : Odd p) :
    Collision (ZMod p) ≃ ZMod p ⊕ {x : ZMod p // x ≠ 0} := by
  have fixed (x : ZMod p) (hx : -x = x) : x = 0 := by
    rcases (ZMod.neg_eq_self_iff x).mp hx with hz | h
    · exact hz
    · obtain ⟨k,hk⟩ := oddp
      omega
  refine {
    toFun := fun z => if same : z.val.1 = z.val.2 then Sum.inl z.val.2 else
      Sum.inr ⟨z.val.2, by
        have opposite := (sq_eq_sq_iff_eq_or_eq_neg.mp z.property).resolve_left same
        intro hz
        exact same (by simpa [hz] using opposite)⟩
    invFun := fun s => match s with
      | .inl x => ⟨(x,x),rfl⟩
      | .inr x => ⟨(-x.val,x.val), by simp⟩
    left_inv := ?_
    right_inv := ?_ }
  · rintro ⟨⟨x,y⟩,hs⟩
    by_cases h : x = y
    · subst x
      simp
    · have opp : x = -y := (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_left h
      simpa [h] using opp.symm
  · intro s
    cases s with
    | inl x => simp
    | inr x =>
      have h : -x.val ≠ x.val := fun eq => x.property (fixed _ eq)
      simp [h]

theorem count_prime {p : Nat} (hp : p.Prime) (oddp : Odd p) [NeZero p] :
    count p = 2*p - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  unfold count
  rw [Fintype.card_congr (primeEquiv oddp), Fintype.card_sum,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq, ZMod.card]
  have := hp.pos
  omega

theorem count_distinct_odd_primes {p q : Nat} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (oddp : Odd p) (oddq : Odd q) (hne : p ≠ q) :
    count (p*q) = (2*p-1)*(2*q-1) := by
  rw [count_mul ((Nat.coprime_primes hp hq).mpr hne), count_prime hp oddp, count_prime hq oddq]

/-- The count and the modulus determine the sum of the two primes. -/
theorem count_plus_twice_sum {p q : Nat} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (oddp : Odd p) (oddq : Odd q) (hne : p ≠ q) :
    count (p*q) + 2*(p+q) = 4*(p*q) + 1 := by
  rw [count_distinct_odd_primes hp hq oddp oddq hne]
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
  simp [Nat.mul_succ, Nat.succ_mul, Nat.mul_add, Nat.add_mul]
  omega

set_option maxRecDepth 4096 in
/-- Direct enumeration of all 225 ordered pairs, independent of the CRT formula. -/
theorem count_fifteen : count 15 = 45 := by decide

end Research.SquareCollisionCount
