module

public import FactoringAux.Search
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! A single field suffices for all prefix decisions on a promised semiprime.
The normalization uses actual rectangles, not the additional dummy coordinates in
the upstream enumeration. No algorithm for evaluating a prefix in polynomial time is assumed. -/

@[expose] public section

namespace Factoring.Three

open Factoring.Aux Finset

abbrev F := ZMod 3

def representative (a : F) : ℕ := (show Fin 3 from a).val

private theorem representative_small {a : ℕ} (h : a < 3) : representative (a : F) = a := by
  have hc : a=0 ∨ a=1 ∨ a=2 := by omega
  rcases hc with rfl | rfl | rfl <;> decide +kernel

def allPrefix (N k x : ℕ) := N.divisors.filter (fun d => d / 2^k = x)
def largePrefix (N k x : ℕ) := (allPrefix N k x).erase 1
def innerPrefix (N k x : ℕ) := (largePrefix N k x).erase N

theorem divisorOfSemiprime {p q d : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hd : d ∣ p*q) (h1 : d ≠ 1) (hN : d ≠ p*q) : d = p ∨ d = q := by
  by_cases h : p ∣ d
  · obtain ⟨e, rfl⟩ := h
    have he : e ∣ q := (Nat.mul_dvd_mul_iff_left hp.pos).mp hd
    rcases (Nat.dvd_prime hq).mp he with rfl | rfl
    · simp
    · exact False.elim (hN rfl)
  · exact Or.inr (((Nat.dvd_prime hq).mp ((hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hd)).resolve_left h1)

theorem innerCard {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (k x : ℕ) :
    (innerPrefix (p*q) k x).card ≤ 2 := by
  apply (Finset.card_le_card (t := {p,q}) ?_).trans Finset.card_le_two
  intro d hd
  obtain ⟨hN,h1,hd',_⟩ := (show d ≠ p*q ∧ d ≠ 1 ∧ d ∈ (p*q).divisors ∧ d / 2^k = x by
    simpa only [innerPrefix,largePrefix,allPrefix,mem_erase,mem_filter] using hd)
  simpa only [mem_insert,mem_singleton] using divisorOfSemiprime hp hq (Nat.mem_divisors.mp hd').1 h1 hN

private theorem erase_count (s : Finset ℕ) (a : ℕ) :
    (s.erase a).card + (if a ∈ s then 1 else 0) = s.card := by
  by_cases h : a ∈ s
  · simpa [h] using Finset.card_erase_add_one h
  · simp [h]

theorem prefixOracle {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (k x : ℕ) :
    representative (((allPrefix (p*q) k x).card : F) - (if 1 / 2^k = x then 1 else 0) -
      (if (p*q) / 2^k = x then 1 else 0)) = (innerPrefix (p*q) k x).card := by
  have hN : 1 < p*q := by nlinarith [hp.two_le,hq.two_le]
  have hnot : p*q ≠ 0 := by omega
  have hne : p*q ≠ 1 := by omega
  have h1mem : 1 ∈ allPrefix (p*q) k x ↔ 1 / 2^k = x := by simp [allPrefix,hnot]
  have hNmem : p*q ∈ largePrefix (p*q) k x ↔ (p*q)/2^k=x := by simp [largePrefix,allPrefix,hnot,hne]
  have h1 := erase_count (allPrefix (p*q) k x) 1
  have h2 := erase_count (largePrefix (p*q) k x) (p*q)
  change (largePrefix (p*q) k x).card + _ = _ at h1
  change (innerPrefix (p*q) k x).card + _ = _ at h2
  have hnat : (allPrefix (p*q) k x).card =
      (innerPrefix (p*q) k x).card + (if 1 / 2^k = x then 1 else 0) +
        (if (p*q)/2^k=x then 1 else 0) := by
    simp only [h1mem] at h1
    simp only [hNmem] at h2
    omega
  have hlt : (innerPrefix (p*q) k x).card < 3 := by have := innerCard hp hq k x; omega
  rw [← representative_small hlt]
  congr 1
  rw [hnat]
  split_ifs <;> push_cast <;> ring

/-- The counting oracle is called once per bit. The only extra work is comparing the two known endpoints. -/
def countFromThree (N k x : ℕ) (c : F) : ℕ :=
  representative (c - (if 1 / 2^k = x then 1 else 0) - (if N / 2^k = x then 1 else 0)) +
  (if N / 2^k = x then 1 else 0)

theorem semiprimeSearch {p q W : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hw : p*q < 2^W)
    (oracle : ℕ → ℕ → F) (ho : ∀ k x, oracle k x = (allPrefix (p*q) k x).card) :
    search (fun k x => countFromThree (p*q) k x (oracle k x)) W = (p*q).minFac := by
  have hn : 1 < p*q := by nlinarith [hp.two_le,hq.two_le]
  have heq : (fun k x => countFromThree (p*q) k x (oracle k x)) = cntPre (p*q) := by
    funext k x
    rw [countFromThree, ho, prefixOracle hp hq]
    have hmem : p*q ∈ largePrefix (p*q) k x ↔ (p*q)/2^k=x := by
      have h0 : p*q ≠ 0 := by omega
      have h1 : p*q ≠ 1 := by omega
      simp [largePrefix,allPrefix,h0,h1]
    have hcnt := erase_count (largePrefix (p*q) k x) (p*q)
    simp only [hmem] at hcnt
    change (innerPrefix (p*q) k x).card + _ = _ at hcnt
    rw [hcnt]
    unfold cntPre
    congr 1
    ext d
    simp only [largePrefix,allPrefix,mem_erase,mem_filter,Nat.mem_divisors]
    by_cases h : d ∣ p*q
    · have hd : 0 < d := Nat.pos_of_dvd_of_pos h (by omega)
      simp [h]
      all_goals omega
    · simp [h]
  rw [heq]
  exact search_eq_minFac hn hw

#print axioms prefixOracle
#print axioms semiprimeSearch

end Factoring.Three
