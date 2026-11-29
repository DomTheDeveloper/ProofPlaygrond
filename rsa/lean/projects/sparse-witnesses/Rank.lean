import SparseWinner

namespace SparseWitness
open OrderSearch

/-- Earlier separating exponents in increasing order, indexed from zero.
The last entry is the second prime's order. -/
def prior (A r s : Nat) (i : Fin (A+1)) :=
  if i.val=A then s else (i.val+1)*r

theorem prior_enumeration {A r s P : Nat} (form : (A+1)*r=P+1)
    (succ : s+1=P) (ap : 1<A) (rp : 2<r) :
    (∀ i j, prior A r s i=prior A r s j → i=j) ∧
    (∀ e, (∃ i, prior A r s i=e) ↔ 0<e ∧ e<P+1 ∧ Separates r s e) := by
  have ar : A*r+r=P+1 := by simpa [Nat.add_mul] using form
  have minor {j : Nat} (lo : 0<j) (hi : j≤A) : 0<j*r ∧ j*r<s := by
    have up := Nat.mul_le_mul_right r hi
    exact ⟨Nat.mul_pos lo (by omega),by omega⟩
  have rlo := Nat.mul_le_mul_right r (show 1≤A by omega)
  simp only [Nat.one_mul] at rlo
  have sp : 2<s := by omega
  have notRS : ¬r∣s := by
    intro yes
    have ret : r∣s+2 := by
      have x := Nat.dvd_mul_left r (A+1)
      rw [form] at x; simpa only [←succ,Nat.add_assoc] using x
    have small := Nat.le_of_dvd (by decide : 0<2) ((Nat.dvd_add_iff_right yes).mpr ret)
    omega
  constructor
  · intro i j eq
    apply Fin.ext
    dsimp only [prior] at eq
    by_cases pi : i.val=A <;> by_cases pj : j.val=A <;> simp only [pi,pj,if_true,if_false] at eq
    · omega
    · have := minor (j:=j.val+1) (by omega) (by have := j.isLt; omega); omega
    · have := minor (j:=i.val+1) (by omega) (by have := i.isLt; omega); omega
    · have same := Nat.eq_of_mul_eq_mul_right (show 0<r by omega) eq; omega
  · intro e
    constructor
    · rintro ⟨i,rfl⟩
      by_cases edge : i.val=A
      · simp only [prior,edge,if_true]
        exact ⟨by omega,by omega,Or.inr ⟨Nat.dvd_refl _,notRS⟩⟩
      · simp only [prior,edge,if_false]
        obtain ⟨pos,ub⟩ := minor (j:=i.val+1) (by omega) (by have := i.isLt; omega)
        exact ⟨pos,by omega,Or.inl ⟨Nat.dvd_mul_left _ _,fun d => by
          have := Nat.le_of_dvd pos d; omega⟩⟩
    · rintro ⟨pos,ub,d⟩
      rcases d with ⟨⟨j,prod⟩,_⟩|⟨⟨j,prod⟩,_⟩
      · rw [Nat.mul_comm] at prod
        have hi : j<A+1 := Nat.lt_of_mul_lt_mul_right (by rwa [←prod,form])
        have pj : j≠0 := by intro z; simp [z] at prod; omega
        let i : Fin (A+1) := ⟨j-1,by omega⟩
        have neq : i.val≠A := by dsimp [i]; omega
        have eq : i.val+1=j := by dsimp [i]; omega
        exact ⟨i,by simp only [prior,neq,if_false,eq,←prod]⟩
      · have hi : j<2 := by
          apply Nat.lt_of_mul_lt_mul_left (a:=s)
          rw [←prod]; omega
        have one : j=1 := by by_cases z : j=0; simp [z] at prod; omega; omega
        have eq : e=s := by simpa [one] using prod
        exact ⟨⟨A,by omega⟩,by simp [prior,eq]⟩

private theorem universal_ratio (h : Nat) :
    2*(2^h+1)*3^(3*(h+2))≤4^(3*(h+2)) := by
  have base := Nat.pow_le_pow_left (by decide : 2*3^3≤4^3) (h+2)
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at base
  have up : 2*(2^h+1)≤2^(h+2) := by
    have pos := Nat.two_pow_pos h
    rw [Nat.pow_add]; change 2*(2^h+1)≤2^h*4; omega
  exact Nat.le_trans (Nat.mul_le_mul_right _ up) base

/-- For every block width, give a parameter beyond which the integer certificate
proves uniqueness. This theorem needs neither an analytic nor a prime-existence axiom. -/
theorem eventual_winner (h : Nat) (ph : 0<h) :
    ∃ M, ∀ m≥M,
      let A := 2^h
      let k := h*(2*m+1)
      let r := firstOrder A m
      let s := secondOrder k
      (∃ xs, Chain (k+1) xs ∧ 2^k+1∈xs ∧ Separates r s (2^k+1)) ∧
      (∀ t xs e, Chain t xs → e∈xs → t≤k+1 → Separates r s e → t=k+1 ∧ e=2^k+1) ∧
      (∀ i j, prior A r s i=prior A r s j → i=j) ∧
      (∀ e, (∃ i, prior A r s i=e) ↔ 0<e ∧ e<2^k+1 ∧ Separates r s e) := by
  let J:=3*(h+2)
  refine ⟨3^J+1,?_⟩
  intro m hm
  have ap : 1<2^h := Nat.one_lt_two_pow (by omega)
  have large : 2<firstOrder (2^h) m := by
    cases m with
    | zero => exact False.elim ((Nat.not_succ_le_zero _) hm)
    | succ t =>
      have lo : 1≤tail (2^h) (t+1) := by dsimp [tail]; omega
      have mul := Nat.mul_le_mul_left (2^h) lo
      simp only [Nat.mul_one] at mul
      unfold firstOrder; omega
  have enough : 3^J≤m*h+1 := by
    have := Nat.mul_le_mul_left m ph
    simp only [Nat.mul_one] at this
    omega
  obtain ⟨ex,only⟩ := winner ph large (universal_ratio h) enough
  have succ : secondOrder (h*(2*m+1))+1=2^(h*(2*m+1)) := by
    unfold secondOrder; have := Nat.two_pow_pos (h*(2*m+1)); omega
  exact ⟨ex,only,prior_enumeration (quotient_form h m) succ ap large⟩

end SparseWitness
#print axioms SparseWitness.prior_enumeration
#print axioms SparseWitness.eventual_winner
