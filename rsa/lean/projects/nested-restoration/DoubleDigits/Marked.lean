module

public import BinaryMultiplication.Results

@[expose] public section

namespace DoubleDigits
open BinaryMultiplication Finset

/-- A row-indexed array is serialized in the same order as the published printer. -/
def dense {m n : ℕ} (B : Fin m → Fin n → Bool) : Instance :=
  ⟨m, n, List.ofFn (fun k : Fin (m*n) =>
    if hi : k.val/n < m then
      if hj : k.val%n < n then B ⟨_,hi⟩ ⟨_,hj⟩ else false
    else false), by simp⟩

theorem dense_entry {m n : ℕ} (B : Fin m → Fin n → Bool) (i : Fin m) (j : Fin n) :
    (dense B).entry i.val j.val = B i j := by
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  have h : i.val*n+j.val < m*n := by
    calc
      i.val*n+j.val < i.val*n+n := by omega
      _ = (i.val+1)*n := by ring
      _ ≤ m*n := Nat.mul_le_mul_right _ i.isLt
  have hd : (i.val*n+j.val)/n = i.val := by
    rw [Nat.mul_comm i.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hm : (i.val*n+j.val)%n = j.val := by simp [Nat.mod_eq_of_lt j.isLt]
  simp [Instance.entry,dense,h,hd,hm,i.isLt,j.isLt]

theorem dense_cover {m n : ℕ} (B : Fin m → Fin n → Bool) (x : Selection n) :
    IsCover (dense B) x ↔ ∀ i, ∃! j : Fin n, x j = true ∧ B i j = true := by
  classical
  have row (i : Fin m) : rowCount (dense B) x i.val =
      (univ.filter (fun j : Fin n => x j = true ∧ B i j = true)).card := by
    change (∑ j ∈ range n, choice x j * ((dense B).entry i.val j).toNat) = _
    rw [← Fin.sum_univ_eq_sum_range]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    rw [dense_entry]
    simp only [choice,j.isLt,dite_eq_left]
    cases x j <;> cases B i j <;> decide
  constructor
  · intro h i
    have k := h i.val i.isLt
    rw [row, Finset.card_eq_one_iff_existsUnique] at k
    simpa using k
  · intro h i hi
    let j : Fin m := ⟨i,hi⟩
    change rowCount (dense B) x j.val = 1
    rw [row, Finset.card_eq_one_iff_existsUnique]
    simpa using h j

theorem canonicalPrinted (I : Instance) (a : ℕ) :
    CanonicalRestores (printPuzzle I) a ↔ Restores (reduce I) a := by
  rw [printPuzzle_correct,canonical_on_image]

/-- The original reduction as an equivalence with definitional control over the selected bits. -/
def arithmeticEquiv (I : Instance) :
    CoverWitness I ≃ {a : ℕ // CanonicalRestores (printPuzzle I) a} where
  toFun x := ⟨encoded I.rows x.val, by
    rw [printPuzzle_correct,canonical_on_image,restores_encoded_iff]
    exact x.property⟩
  invFun a := ⟨decode I.cols a.val, by
    have h := (canonicalPrinted I a.val).mp a.property
    have hf := ((restores_iff I _).mp h).1
    apply (restores_encoded_iff I _).mp
    rw [encode_decode I hf]
    exact h⟩
  left_inv x := Subtype.ext (decode_encode _ _ _)
  right_inv a := by
    refine Subtype.ext ?_
    change encoded I.rows (decode I.cols a.val) = a.val
    have h := (canonicalPrinted I a.val).mp a.property
    exact encode_decode I ((restores_iff I _).mp h).1

theorem arithmetic_bit (I : Instance) (x : CoverWitness I) (j : Fin I.cols) :
    ((arithmeticEquiv I x).val).testBit (width I.cols * j.val) = x.val j :=
  congrFun (decode_encode I.rows I.cols x.val) j

/-- Pull back a constraint on the observed value through a witness equivalence. -/
def restrictEquiv {A B K : Type} (e : A ≃ B) (f : A → K) (g : B → K)
    (agree : ∀ a, g (e a) = f a) (k : K) :
    {a : A // f a = k} ≃ {b : B // g b = k} where
  toFun a := ⟨e a.val,(agree _).trans a.property⟩
  invFun b := ⟨e.symm b.val, by rw [← agree,e.apply_symm_apply]; exact b.property⟩
  left_inv a := Subtype.ext (e.symm_apply_apply _)
  right_inv b := Subtype.ext (e.apply_symm_apply _)

/-- Witnesses admitted by printing digits at specified positions in the multiplicand. -/
abbrev Fiber {I : Instance} {X : Type} (idx : X → Fin I.cols) (v : X → Bool) :=
  {a : {n : ℕ // CanonicalRestores (printPuzzle I) n} //
    (fun i => a.val.testBit (width I.cols * (idx i).val)) = v}

def markedEquiv (I : Instance) {X : Type} (idx : X → Fin I.cols) (v : X → Bool) :
    {a : CoverWitness I // (fun i => a.val (idx i)) = v} ≃ Fiber idx v :=
  restrictEquiv (arithmeticEquiv I) _ _ (fun a => funext (fun i => arithmetic_bit I a (idx i))) v

end DoubleDigits
