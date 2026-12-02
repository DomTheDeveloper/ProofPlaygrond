module

public import BinaryMultiplication.Uniform
public import BinaryMultiplication.Verifier

@[expose] public section

namespace BinaryMultiplication

/-- Every multi-digit numeral starts with 1. A single zero is a legal numeral. -/
def topMask : ℕ → Mask
  | 0 => []
  | 1 => [none]
  | k+2 => plainRow (k+1) true

@[simp] theorem topMask_length (k : ℕ) : (topMask k).length = k := by
  match k with
  | 0 | 1 => rfl
  | k+2 => simp [topMask,plainRow]

theorem topMask_fits {n a : ℕ} (hn : 0 < n) :
    Fits (topMask n) a ↔ a < 2^n ∧ (n=1 ∨ 2^(n-1) ≤ a) := by
  match n with
  | 0 => omega
  | 1 => simp [topMask,Fits,agrees]
  | k+2 =>
    change Fits (plainRow (k+1) true) a ↔ _
    rw [plainRow_eq]
    change Fits (headed (k+1) (fun _ => none)) a ↔ _
    rw [fits_headed]
    simp [and_comm]

def shape (P : Puzzle) : Puzzle :=
  ⟨topMask P.factor.length,P.multiplier,topMask P.product.length,P.partials.map (fun M => topMask M.length)⟩

def layoutOK (P : Puzzle) : Bool :=
  decide (0 < P.factor.length) && decide (0 < P.product.length) &&
    (decide (P.multiplier.length = 1) || (P.multiplier.getLast? == some true)) &&
    P.partials.all (fun M => decide (0 < M.length))

/-- The source masks, every partial row, the fully printed multiplier, and the leading-digit rules. -/
def CanonicalRestores (P : Puzzle) (a : ℕ) : Prop :=
  layoutOK P = true ∧ Restores P a ∧ Restores (shape P) a

theorem printed_last (I : Instance) : (printedWord I).getLast? = some true := by
  rw [List.getLast?_eq_getElem?]
  simp only [printedWord,List.length_ofFn,Nat.add_sub_cancel,List.getElem?_ofFn,
    Nat.lt_succ_self,dite_true,printedBit,eq_self,ite_true]

theorem rowMask_nonempty (h : ℕ) (b : Bool) : 0 < (rowMask h b).length := by
  cases b <;> simp [rowMask,headed]

theorem reduce_layout (I : Instance) : layoutOK (reduce I) = true := by
  unfold layoutOK reduce
  simp only [factorMask,productMask,headed,tabulate_length,printed_last,
    beq_self_eq_true,Bool.or_true,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨by omega,by omega⟩,?_⟩
  intro M hM
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hM
  exact rowMask_nonempty _ _

theorem fit_top_of_headed {h a : ℕ} {f : ℕ → Option Bool} (hv : Fits (headed h f) a) :
    Fits (topMask (h+1)) a := by
  obtain ⟨hl,hu,_⟩ := fits_headed.mp hv
  exact (topMask_fits (by omega)).mpr ⟨hu,Or.inr (by simpa using hl)⟩

theorem shape_rows (h a : ℕ) (w : List Bool) (hl : 2^h ≤ a) (hu : a < 2^(h+1)) :
    List.Forall₂ (fun bit row => Fits row (partialValue a bit)) w
      ((w.map (rowMask h)).map (fun M => topMask M.length)) := by
  induction w with
  | nil => exact .nil
  | cons b bs ih =>
    apply List.Forall₂.cons _ ih
    cases b with
    | false => change Fits [none] 0; simp [Fits,agrees]
    | true =>
      change Fits (topMask (headed h (fun _ => none)).length) a
      rw [headed,tabulate_length]
      exact (topMask_fits (by omega)).mpr ⟨hu,Or.inr (by simpa using hl)⟩

theorem canonical_on_image (I : Instance) (a : ℕ) :
    CanonicalRestores (reduce I) a ↔ Restores (reduce I) a := by
  constructor
  · exact fun h => h.2.1
  · intro h
    obtain ⟨hf,hz⟩ := (restores_iff I a).mp h
    have hb := fits_headed.mp hf
    refine ⟨reduce_layout I,h,?_⟩
    change Fits (topMask (factorMask _ _).length) a ∧
      Fits (topMask (productMask _ _).length) (a * value (printedWord I)) ∧ _
    simp only [factorMask,productMask,headed,tabulate_length,printed_value]
    exact ⟨fit_top_of_headed hf,fit_top_of_headed hz,shape_rows _ _ _ hb.1 hb.2.1⟩

def canonicalEquiv (I : Instance) :
    CoverWitness I ≃ {a : ℕ // CanonicalRestores (printPuzzle I) a} := by
  rw [printPuzzle_correct]
  exact (coverEquivRestoration I).trans (Equiv.subtypeEquivRight (fun a => (canonical_on_image I a).symm))

theorem canonical_exactCover_iff (I : Instance) :
    (∃ x, IsCover I x) ↔ ∃ a, CanonicalRestores (printPuzzle I) a := by
  rw [printPuzzle_correct]
  simp only [canonical_on_image]
  exact exactCover_iff_restorable I

theorem shape_cells (P : Puzzle) : (shape P).cells = P.cells := by
  unfold shape Puzzle.cells
  simp only [topMask_length,List.map_map,Function.comp_def]

def serialSize (P : Puzzle) := P.cells + P.partials.length + 4

/-- Two bit-level passes check both the original masks and the leading-digit masks. -/
def verify (P : Puzzle) (w : Verifier.Word) : Bool × ℕ :=
  let c := Verifier.check P w
  let d := Verifier.check (shape P) w
  (layoutOK P && c.1 && d.1,c.2+d.2+8*serialSize P+8)

theorem verify_iff (P : Puzzle) (w : Verifier.Word) :
    (verify P w).1 = true ↔ w.length = P.factor.length ∧ CanonicalRestores P (Verifier.num w) := by
  simp only [verify,Bool.and_eq_true,Verifier.check_correct,CanonicalRestores,shape,topMask_length]
  tauto

theorem verify_cost (P : Puzzle) (w : Verifier.Word) :
    (verify P w).2 ≤ 80*(serialSize P+w.length+2)^2 := by
  have h := Verifier.check_cost P w
  have h' := Verifier.check_cost (shape P) w
  rw [shape_cells] at h'
  let S := serialSize P+w.length+2
  have hh : P.cells+w.length+2 ≤ S := by unfold S serialSize; omega
  have hb : serialSize P+1 ≤ S := by unfold S; omega
  have hsq := Nat.pow_le_pow_left hh 2
  have hss : S ≤ S^2 := by simpa [pow_two] using Nat.le_mul_self S
  change (Verifier.check P w).2+(Verifier.check (shape P) w).2+8*serialSize P+8 ≤ 80*S^2
  nlinarith only [h,h',hsq,hb,hss]

theorem verifier_characterization (P : Puzzle) : (∃ a, CanonicalRestores P a) ↔
    ∃ w : Verifier.Word, w.length = P.factor.length ∧ (verify P w).1 = true := by
  constructor
  · rintro ⟨a,h⟩
    let w := List.ofFn (fun i : Fin P.factor.length => a.testBit i.val)
    have hw : w.length = P.factor.length := by simp [w]
    have hv : Verifier.num w = a := (Verifier.value_eq w).symm.trans (value_bits h.2.1.1.1)
    exact ⟨w,hw,(verify_iff P w).mpr ⟨hw,hv ▸ h⟩⟩
  · rintro ⟨w,_,hw⟩; exact ⟨_,((verify_iff P w).mp hw).2⟩

end BinaryMultiplication
