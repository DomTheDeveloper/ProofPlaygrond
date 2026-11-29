module

public import OnePass
public import FactoringAux.MulCount

/-! Weighted readout on the good settings of Rudich and Rousseau's multiplication
network. The bijection argument is adapted from their Apache-2.0 proof good_card
at c91cc3f4947caca8977e81a5d14244f73b5ae2b1. -/

@[expose] public section

namespace OnePass.Network

open Finset Factoring.Aux

variable (s : ℕ)

def first (z : ∀ i, mS s i) := numOf (pL s) (digN s (fun r => z (.faP r))) (pL s)

open Classical in
theorem good_sum (N k x : ℕ) (hN1 : 1 ≤ N) (hN : N < 2^(pL s * pL s)) (f : ℕ → ℕ) :
    ∑ z ∈ univ.filter (mulG s ℤ N k x).Good, f (first s z) =
    ∑ d ∈ N.divisors.filter (fun d => d / 2^k = x), f d := by
  have hNd : ∀ d, d ∣ N → d < 2 ^ (pL s * pL s) := fun d hd =>
    lt_of_le_of_lt (Nat.le_of_dvd (by omega) hd) hN
  refine sum_nbij' (fun z => numOf (pL s) (digN s (fun r => z (.faP r))) (pL s))
    (fun d => asm s (dig s d) (dig s (N / d))) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    have hpin := good_pinned s N k x z hz
    rw [hpin] at hz
    obtain ⟨hF, hC⟩ := (good_asm_iff s N k x _ _).mp hz
    replace hC := (carryOK_iff s N hN _ _).mp hC
    simp only [mem_filter, Nat.mem_divisors]
    exact ⟨⟨Dvd.intro _ hC, by omega⟩, (faOK_iff s k x _).mp hF⟩
  · intro d hd
    simp only [mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdN, -⟩, hx⟩ := hd
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [good_asm_iff, faOK_iff, carryOK_iff s N hN, numOf_dig s d (hNd d hdN),
      numOf_dig s (N / d) (hNd _ (Nat.div_dvd_of_dvd hdN))]
    exact ⟨hx, Nat.mul_div_cancel' hdN⟩
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    have hpin := good_pinned s N k x z hz
    have hz' := hz
    rw [hpin] at hz'
    obtain ⟨-, hC⟩ := (good_asm_iff s N k x _ _).mp hz'
    replace hC := (carryOK_iff s N hN _ _).mp hC
    have hp0 : 0 < numOf (pL s) (digN s fun r => z (.faP r)) (pL s) := by
      rcases Nat.eq_zero_or_pos (numOf (pL s) (digN s fun r => z (.faP r)) (pL s)) with h | h
      · rw [h, zero_mul] at hC; omega
      · exact h
    have hq : N / numOf (pL s) (digN s fun r => z (.faP r)) (pL s) =
        numOf (pL s) (digN s fun r => z (.faQ r)) (pL s) := by
      rw [← hC, Nat.mul_div_cancel_left _ hp0]
    show asm s (dig s (numOf (pL s) (digN s (fun r => z (.faP r))) (pL s))) (dig s (N / _)) = z
    rw [hq]
    exact (congrArg₂ (asm s) (dig_numOf s _) (dig_numOf s _)).trans hpin.symm
  · intro d hd
    simp only [mem_filter, Nat.mem_divisors] at hd
    show numOf (pL s) (digN s (dig s d)) (pL s) = d
    exact numOf_dig s d (hNd d hd.1.1)
  · intro z _
    rfl

theorem mark_set {ι : Type*} [DecidableEq ι] (m : ℕ) (u : Finset ι) (a : ι → ℕ) :
    (∏ j ∈ u, (1+m*a j)) ≡ 1+m*∑ j ∈ u, a j [MOD m*m] := by
  induction u using Finset.induction_on with
  | empty => simp; rfl
  | insert j u hj ih =>
    rw [prod_insert hj,sum_insert hj]
    exact (ih.mul_left _).trans (OnePass.mark_mul _ _ _)

/-- Each indexed digit is read from a first-operand input gate. -/
def chunk (z : ∀ i, mS s i) (j : ℕ) :=
  digN s (fun r => z (.faP r)) j * 2^(pL s*j)

theorem local_mark (m : ℕ) (z : ∀ i, mS s i) :
    (∏ j ∈ range (pL s), (1+m*chunk s z j)) ≡ 1+m*first s z [MOD m*m] :=
  mark_set m _ _

open Classical in
theorem weighted_value (N k x m : ℕ) (hN1 : 1≤N) (hN : N<2^(pL s * pL s)) :
    (∑ z ∈ univ.filter (mulG s ℤ N k x).Good, ∏ j ∈ range (pL s), (1+m*chunk s z j)) ≡
      ∑ d ∈ N.divisors.filter (fun d => d/2^k=x), (1+m*d) [MOD m*m] := by
  rw [← good_sum s N k x hN1 hN (fun d => 1+m*d)]
  let u := univ.filter (mulG s ℤ N k x).Good
  change (∑ z ∈ u, _) ≡ (∑ z ∈ u, _) [MOD m*m]
  induction u using Finset.induction_on with
  | empty => simp; rfl
  | insert z u hz ih =>
    rw [sum_insert hz,sum_insert hz]
    exact (local_mark s m z).add ih

open Classical in
noncomputable def markedSettings (N k m : ℕ) :=
  ∑ z ∈ univ.filter (mulG s ℤ N k 0).Good, ∏ j ∈ range (pL s), (1+m*chunk s z j)

/-- One residue of the actual valid multiplication settings, corrected for the public
divisor 1, decodes to the smaller prime. All nontrivial factor sizes are permitted. -/
theorem network_recovers {p q k m : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hle : p≤q) (hsmall : p*q < (2^k)^2) (hcut : 2^k ≤ p*q)
    (hm : 2*(2^k)≤m) (hcapacity : p*q < 2^(pL s*pL s)) :
    let r := (markedSettings s (p*q) k m + (m*m-(1+m))) % (m*m)
    decode (p*q) (r%m) (r/m) = p := by
  classical
  have hpB : p<2^k := by
    by_contra! h
    have a := Nat.mul_le_mul h h
    have b := Nat.mul_le_mul_left p hle
    rw [pow_two] at hsmall
    omega
  have hn := Nat.mul_ne_zero hp.ne_zero hq.ne_zero
  have hpos := Nat.pow_pos (n:=k) (by decide : 0<2)
  have hp1 := hp.one_lt
  have hset : ((p*q).divisors.filter (fun d => d/2^k=0)) =
      insert 1 (eligible (p*q) (2^k)) := by
    ext d
    simp only [eligible,mem_filter,mem_insert]
    have hz : d/2^k=0 ↔ d<2^k := Nat.div_eq_zero_iff_lt hpos
    rw [hz]
    constructor
    · rintro ⟨hd,hs⟩
      by_cases he : d=1
      · exact Or.inl he
      · have hdp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.pos_of_ne_zero hn)
        exact Or.inr ⟨hd,by omega,hs⟩
    · rintro (rfl | ⟨hd,_,hs⟩)
      · exact ⟨Nat.mem_divisors.mpr ⟨one_dvd _,hn⟩,by omega⟩
      · exact ⟨hd,hs⟩
  have hnot : 1 ∉ eligible (p*q) (2^k) := by simp [eligible]
  have hval := weighted_value s (p*q) k 0 m (Nat.pos_of_ne_zero hn) hcapacity
  rw [hset,sum_insert hnot] at hval
  simp only [Nat.mul_one] at hval
  let A := ∑ d ∈ eligible (p*q) (2^k), (1+m*d)
  change markedSettings s (p*q) k m ≡ 1+m+A [MOD m*m] at hval
  have h2 : 2≤m := by omega
  have hleM : 1+m≤m*m := by nlinarith [Nat.mul_le_mul h2 (le_refl m)]
  have equiv : markedSettings s (p*q) k m + (m*m-(1+m)) ≡ A [MOD m*m] := by
    calc
      _ ≡ (1+m+A)+(m*m-(1+m)) [MOD m*m] := hval.add_right _
      _ = A + m*m := by omega
      _ ≡ A [MOD m*m] := by show (A+m*m)%(m*m)=A%(m*m); simp
  dsimp only
  rw [show (markedSettings s (p*q) k m + (m*m-(1+m)))%(m*m) = A%(m*m) from equiv]
  exact packed_recovers hp hq hle hpB hcut hm

#print axioms network_recovers
#print axioms good_sum
#print axioms local_mark
#print axioms weighted_value

end OnePass.Network
