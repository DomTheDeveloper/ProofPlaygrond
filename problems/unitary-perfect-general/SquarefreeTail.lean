import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-! Uniqueness of the squarefree odd completion of a prescribed collection
of prime-power components. Dom the Developer. -/

namespace UnitarySquarefreeTail

def numerator (s : Finset ℕ) : ℕ := ∏ p ∈ s, (p + 1)
def denominator (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

def OddPrimes (s : Finset ℕ) : Prop := ∀ p ∈ s, p.Prime ∧ Odd p

private theorem top_mem {s t : Finset ℕ} {p : ℕ}
    (hs : OddPrimes s) (ht : OddPrimes t) (hps : p ∈ s)
    (hmax : ∀ q ∈ s, q ≤ p)
    (h : numerator s * denominator t = numerator t * denominator s) : p ∈ t := by
  obtain ⟨hp, ho⟩ := hs p hps
  have hds : p ∣ denominator s := Finset.dvd_prod_of_mem _ hps
  have hd : p ∣ numerator s * denominator t := h ▸ dvd_mul_of_dvd_right hds _
  rcases hp.dvd_mul.mp hd with hns | hdt
  · obtain ⟨q,hq,hdiv⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q+1)).mp hns
    by_cases he : q=p
    · subst q
      exact (hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl p)).mpr hdiv)).elim
    · obtain ⟨x,hx⟩ := (hs q hq).2
      obtain ⟨y,hy⟩ := ho
      have hm := hmax q hq
      have hh := Nat.le_of_dvd (Nat.succ_pos q) hdiv
      omega
  · obtain ⟨q,hq,hdiv⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hdt
    exact ((ht q hq).1.dvd_iff_eq hp.ne_one).mp hdiv ▸ hq

private theorem erase_balance {s t : Finset ℕ} {p : ℕ}
    (hp : 0 < p) (hs : p ∈ s) (ht : p ∈ t)
    (h : numerator s * denominator t = numerator t * denominator s) :
    numerator (s.erase p) * denominator (t.erase p) =
      numerator (t.erase p) * denominator (s.erase p) := by
  unfold numerator denominator at *
  rw [← Finset.prod_erase_mul s (fun q : ℕ => q+1) hs,
      ← Finset.prod_erase_mul t (fun q : ℕ => q+1) ht,
      ← Finset.prod_erase_mul s (fun q : ℕ => q) hs,
      ← Finset.prod_erase_mul t (fun q : ℕ => q) ht] at h
  apply Nat.eq_of_mul_eq_mul_right (show 0 < (p+1)*p by positivity)
  convert h using 1 <;> ring

private theorem bounded_injective (m : ℕ) (s t : Finset ℕ)
    (hs : OddPrimes s) (ht : OddPrimes t)
    (bs : ∀ q ∈ s, q ≤ m) (bt : ∀ q ∈ t, q ≤ m)
    (h : numerator s * denominator t = numerator t * denominator s) : s = t := by
  induction m generalizing s t with
  | zero =>
    ext q
    constructor
    · intro hq
      have := bs q hq
      have := (hs q hq).1.pos
      omega
    · intro hq
      have := bt q hq
      have := (ht q hq).1.pos
      omega
  | succ m ih =>
    by_cases hps : m+1 ∈ s
    · have hpt := top_mem hs ht hps bs h
      have h' := erase_balance (p := m+1) (by omega) hps hpt h
      have eq' := ih (s.erase (m+1)) (t.erase (m+1))
        (fun q hq => hs q (Finset.mem_of_mem_erase hq))
        (fun q hq => ht q (Finset.mem_of_mem_erase hq))
        (fun q hq => by
          obtain ⟨hne,hq'⟩ := Finset.mem_erase.mp hq
          have := bs q hq'
          omega)
        (fun q hq => by
          obtain ⟨hne,hq'⟩ := Finset.mem_erase.mp hq
          have := bt q hq'
          omega) h'
      simpa [Finset.insert_erase hps, Finset.insert_erase hpt] using
        congrArg (insert (m+1)) eq'
    · have hpt : m+1 ∉ t := fun hqt => hps (top_mem ht hs hqt bt h.symm)
      apply ih s t hs ht _ _ h
      · intro q hq
        have := bs q hq
        have : q ≠ m+1 := fun e => hps (e ▸ hq)
        omega
      · intro q hq
        have := bt q hq
        have : q ≠ m+1 := fun e => hpt (e ▸ hq)
        omega

/-- The products of (p+1)/p distinguish all finite sets of odd primes. -/
theorem ratio_injective {s t : Finset ℕ} (hs : OddPrimes s) (ht : OddPrimes t)
    (h : numerator s * denominator t = numerator t * denominator s) : s = t := by
  apply bounded_injective ((s ∪ t).sup id) s t hs ht _ _ h
  · intro q hq
    exact Finset.le_sup (f := id) (Finset.mem_union_left t hq)
  · intro q hq
    exact Finset.le_sup (f := id) (Finset.mem_union_right s hq)

/-- A prescribed positive residual balance has at most one squarefree odd tail. -/
theorem completion_unique {a b : ℕ} (hb : 0 < b) {s t : Finset ℕ}
    (hs : OddPrimes s) (ht : OddPrimes t)
    (bs : a * denominator s = b * numerator s)
    (bt : a * denominator t = b * numerator t) : s = t := by
  apply ratio_injective hs ht
  apply Nat.eq_of_mul_eq_mul_left hb
  calc
    b * (numerator s * denominator t) = (b * numerator s) * denominator t := by ring
    _ = (b * numerator t) * denominator s := by rw [← bs, ← bt]; ring
    _ = b * (numerator t * denominator s) := by ring

end UnitarySquarefreeTail
