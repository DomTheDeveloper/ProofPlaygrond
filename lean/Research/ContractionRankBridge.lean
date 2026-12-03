import Research.ContractionCover
import Research.ContractionMixed
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Basic

/-!
# From simultaneous Walsh diagonalization to the two actual cut ranks

Author: Dom the Developer

The rank/count bridge is valid over any field under the explicit spectral
certificate; the intended application is the field of three elements.
The model is the four-index, full-block tensor in
`problems/rsa/artifacts/factoring-exponents/contraction/original-notes.md`.
The row cut groups `(x,y)|(v,u)`; the other cut groups `(x,u)|(v,y)`.
They are two flattenings of ONE tensor, not unrelated matrices.

A mode has one eight-valued XOR key per block, a subset Q of nonzero frequency
positions, and one of seven nonzero frequencies at each position in Q. These
are the actual 64^t Walsh-mode coordinates, explicitly equivalent to a pair
of eight-valued words. The row diagonal coefficient is a_Q; the other cut has
a_(complement Q), because exchanging the cuts exchanges R and C.

`SpectralCertificate` requires the two stated diagonalizations and a left
inverse for their common basis matrix. It does not assume either rank formula.
The archived `TernaryBlock`/`TernaryTensor` files establish ingredients of this
certificate for the upstream signed-octonion crossing, but those archived
modules and their upstream dependency are NOT imported here. Instantiating
this certificate for that crossing remains a separate integration obligation.

Conditional on this explicit certificate, all mode counts and exact matrix
ranks are proved below, including zero coefficients and empty support. Nothing
identifies matrix rank with arithmetic operation count or factoring runtime.
-/

namespace Research.ContractionRankBridge

open Finset Matrix Research.ContractionCover

variable {F : Type*} [Field F] [DecidableEq F]
abbrev Label (t : ℕ) := Finset (Fin t)
abbrev Wire (t : ℕ) := Fin t → Fin 8
abbrev Side (t : ℕ) := Wire t × Wire t
abbrev Tensor (F : Type*) (t : ℕ) := Wire t → Wire t → Wire t → Wire t → F

/-- The first physical cut, with the far pair in the documented `(v,u)` order. -/
def rowFlatten {t : ℕ} (T : Tensor F t) : Matrix (Side t) (Side t) F :=
  fun a b => T a.1 a.2 b.2 b.1

/-- The second physical cut, with rows `(x,u)` and columns `(v,y)`. -/
def columnFlatten {t : ℕ} (T : Tensor F t) : Matrix (Side t) (Side t) F :=
  fun a b => T a.1 b.2 a.2 b.1

omit [Field F] [DecidableEq F] in
theorem columnFlatten_eq_rowFlatten_swap {t : ℕ} (T : Tensor F t) :
    columnFlatten T = rowFlatten (fun x y u v => T x u y v) := rfl

/-- The keys and nonzero frequencies belonging to a single support label. -/
abbrev ModeFiber (t : ℕ) (Q : Label t) := Wire t × (Q → Fin 7)
abbrev Mode (t : ℕ) := Σ Q : Label t, ModeFiber t Q

/-- Expand the seven-valued nonzero frequencies into eight-valued coordinates. -/
def frequency {t : ℕ} (mode : Mode t) (i : Fin t) : Fin 8 :=
  if member : i ∈ mode.1 then (mode.2.2 ⟨i, member⟩).succ else 0

def frequencySupport {t : ℕ} (word : Wire t) : Label t :=
  univ.filter (fun i => word i ≠ 0)

theorem frequencySupport_frequency {t : ℕ} (mode : Mode t) :
    frequencySupport (frequency mode) = mode.1 := by
  ext i
  by_cases member : i ∈ mode.1 <;> simp [frequencySupport, frequency, member]

/-- Forget the split-support representation and expose the raw key/frequency pair. -/
def decodeMode {t : ℕ} (mode : Mode t) : Side t := (mode.2.1, frequency mode)

def encodeMode {t : ℕ} (raw : Side t) : Mode t :=
  ⟨frequencySupport raw.2, raw.1, fun i =>
    (raw.2 i).pred (by simpa [frequencySupport] using i.property)⟩

theorem decodeMode_encodeMode {t : ℕ} (raw : Side t) :
    decodeMode (encodeMode raw) = raw := by
  apply Prod.ext
  · rfl
  · funext i
    by_cases zero : raw.2 i = 0 <;>
      simp [decodeMode, encodeMode, frequency, frequencySupport, zero]

theorem decodeMode_injective (t : ℕ) : Function.Injective (@decodeMode t) := by
  intro a b same
  have keys := congrArg Prod.fst same
  have frequencies := congrArg Prod.snd same
  have labels : a.1 = b.1 := by
    simpa only [decodeMode, frequencySupport_frequency] using
      congrArg frequencySupport frequencies
  rcases a with ⟨A, keysA, freqA⟩
  rcases b with ⟨B, keysB, freqB⟩
  dsimp at labels
  subst B
  apply Sigma.mk.inj_iff.mpr
  refine ⟨rfl, ?_⟩
  apply heq_of_eq
  apply Prod.ext
  · exact keys
  · funext i
    have value := congrFun frequencies i.val
    simpa only [decodeMode, frequency, dite_eq_left i.property, Fin.succ_inj] using value

/-- The mode indexing is an exact reindexing of 64^t Walsh coordinates. -/
def modeEquivRaw (t : ℕ) : Mode t ≃ Side t where
  toFun := decodeMode
  invFun := encodeMode
  left_inv mode := decodeMode_injective t (decodeMode_encodeMode (decodeMode mode))
  right_inv := decodeMode_encodeMode

theorem modeFiber_card (t : ℕ) (Q : Label t) :
    Fintype.card (ModeFiber t Q) = rowDim t Q.card := by
  simp [ModeFiber, Wire, rowDim]

theorem mode_card (t : ℕ) : Fintype.card (Mode t) = 64 ^ t := by
  rw [Fintype.card_congr (modeEquivRaw t)]
  simp only [Side, Wire, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [← mul_pow]
  norm_num

/-- Actual nonzero coefficient support over the chosen field. -/
def coefficientSupport {t : ℕ} (a : Label t → F) : Finset (Label t) :=
  univ.filter (fun Q => a Q ≠ 0)

noncomputable def coefficientDiagonal {t : ℕ} (a : Label t → F) : Matrix (Mode t) (Mode t) F := by
  classical
  exact Matrix.diagonal (fun mode => a mode.1)

theorem nonzero_mode_count {t : ℕ} (a : Label t → F) :
    Fintype.card {mode : Mode t // a mode.1 ≠ 0} =
      ∑ Q ∈ coefficientSupport a, rowDim t Q.card := by
  rw [Fintype.card_congr (Equiv.subtypeSigmaEquiv (ModeFiber t) (fun Q => a Q ≠ 0)),
    Fintype.card_sigma]
  simp only [modeFiber_card]
  simpa only [coefficientSupport, Finset.subtype_univ] using
    (Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
      (p := fun Q : Label t => a Q ≠ 0) (fun Q => rowDim t Q.card))

/-- The standard diagonal-rank identity with scalar and index types abstract. -/
theorem diagonal_rank_count {K ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] [DecidableEq K] (weight : ι → K) :
    (Matrix.diagonal weight).rank = Fintype.card {i // weight i ≠ 0} :=
  Matrix.rank_diagonal weight

theorem rank_coefficientDiagonal {t : ℕ} (a : Label t → F) :
    (coefficientDiagonal a).rank = ∑ Q ∈ coefficientSupport a, rowDim t Q.card := by
  classical
  calc
    (coefficientDiagonal a).rank = Fintype.card {mode : Mode t // a mode.1 ≠ 0} :=
      diagonal_rank_count (fun mode : Mode t => a mode.1)
    _ = _ := nonzero_mode_count a

def complementEquiv (t : ℕ) : Label t ≃ Label t where
  toFun Q := Qᶜ
  invFun Q := Qᶜ
  left_inv Q := compl_compl Q
  right_inv Q := compl_compl Q

/-- Complementing the active-frequency subset gives the opposite-cut dimensions. -/
theorem complement_support_sum {t : ℕ} (a : Label t → F) :
    (∑ Q ∈ coefficientSupport (fun Q => a Qᶜ), rowDim t Q.card) =
      ∑ Q ∈ coefficientSupport a, colDim t Q.card := by
  apply Finset.sum_equiv (complementEquiv t)
  · intro Q
    simp [complementEquiv, coefficientSupport]
  · intro Q _
    have complementCard : (Qᶜ).card = t - Q.card := by
      rw [Finset.card_compl]
      simp only [Fintype.card_fin]
    change rowDim t Q.card = colDim t (Qᶜ).card
    rw [rowDim, colDim, complementCard, Nat.sub_sub_self (card_finset_fin_le Q)]

theorem rank_complement_diagonal {t : ℕ} (a : Label t → F) :
    (coefficientDiagonal (fun Q => a Qᶜ)).rank =
      ∑ Q ∈ coefficientSupport a, colDim t Q.card := by
  rw [rank_coefficientDiagonal, complement_support_sum]

omit [DecidableEq F] in
/-- A left-invertible change of coordinates preserves the rank of a congruence.
The proof is a rank sandwich, so it works for the rectangular indexing too. -/
theorem rank_congruence_of_leftInverse {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (V : Matrix m n F) (W : Matrix n m F) (D : Matrix n n F)
    (inverse : W * V = 1) : (V * D * V.transpose).rank = D.rank := by
  have inverseTranspose : V.transpose * W.transpose = 1 := by
    rw [← Matrix.transpose_mul, inverse, Matrix.transpose_one]
  have recovered : W * (V * D * V.transpose) * W.transpose = D := by
    calc
      W * (V * D * V.transpose) * W.transpose =
          (W * V) * D * (V.transpose * W.transpose) := by simp only [Matrix.mul_assoc]
      _ = D := by rw [inverse, inverseTranspose, Matrix.one_mul, Matrix.mul_one]
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left (V * D) V.transpose).trans
      (Matrix.rank_mul_le_right V D)
  · calc
      D.rank = (W * (V * D * V.transpose) * W.transpose).rank := by rw [recovered]
      _ ≤ (W * (V * D * V.transpose)).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (V * D * V.transpose).rank := Matrix.rank_mul_le_right _ _

/-- Explicit structural assumptions connecting one tensor's two physical cuts
to its common Walsh basis. No matrix-rank identity is assumed here. -/
structure SpectralCertificate (t : ℕ) (T : Tensor F t) (a : Label t → F) where
  basis : Matrix (Side t) (Mode t) F
  inverse : Matrix (Mode t) (Side t) F
  inverse_mul_basis : inverse * basis = 1
  row_diagonalization : rowFlatten T = basis * coefficientDiagonal a * basis.transpose
  column_diagonalization : columnFlatten T =
    basis * coefficientDiagonal (fun Q => a Qᶜ) * basis.transpose

/-- The original characteristic-three tensor type. -/
abbrev TernaryTensor (t : ℕ) := Tensor (ZMod 3) t

/-- Specialization of the structural certificate to the original field. -/
abbrev TernarySpectralCertificate (t : ℕ) (T : TernaryTensor t)
    (a : Label t → ZMod 3) := SpectralCertificate t T a

theorem row_rank {t : ℕ} {T : Tensor F t} {a : Label t → F}
    (certificate : SpectralCertificate t T a) :
    (rowFlatten T).rank = ∑ Q ∈ coefficientSupport a, rowDim t Q.card := by
  rw [certificate.row_diagonalization,
    rank_congruence_of_leftInverse certificate.basis certificate.inverse _
      certificate.inverse_mul_basis]
  exact rank_coefficientDiagonal a

theorem column_rank {t : ℕ} {T : Tensor F t} {a : Label t → F}
    (certificate : SpectralCertificate t T a) :
    (columnFlatten T).rank = ∑ Q ∈ coefficientSupport a, colDim t Q.card := by
  rw [certificate.column_diagonalization,
    rank_congruence_of_leftInverse certificate.basis certificate.inverse _
      certificate.inverse_mul_basis]
  exact rank_complement_diagonal a

/-- This is the exact missing numerical-to-rank identification, conditional on
the stated simultaneous spectral certificate for the actual two cuts. -/
theorem rank_product_eq_dimensionProduct {t : ℕ} {T : Tensor F t} {a : Label t → F}
    (certificate : SpectralCertificate t T a) :
    (rowFlatten T).rank * (columnFlatten T).rank =
      dimensionProduct t (coefficientSupport a) := by
  rw [row_rank certificate, column_rank certificate]
  rfl

theorem rank_product_support_bound {t : ℕ} {T : Tensor F t} {a : Label t → F}
    (certificate : SpectralCertificate t T a) :
    448 ^ t * (coefficientSupport a).card ^ 2 ≤
      (rowFlatten T).rank * (columnFlatten T).rank := by
  rw [rank_product_eq_dimensionProduct certificate]
  exact support_dimension_bound t (coefficientSupport a)

/-- The existing cover inequality now transfers to actual cut ranks, with all
spectral and support-cover obligations explicit. -/
theorem rank_cover_tradeoff {ι : Type*} (t : ℕ) (pieces : Finset ι)
    (T : ι → Tensor F t) (a : ι → Label t → F) (R : ℕ)
    (certificates : ∀ i ∈ pieces, SpectralCertificate t (T i) (a i))
    (cover : ∀ Q : Label t, ∃ i ∈ pieces, Q ∈ coefficientSupport (a i))
    (cap : ∀ i ∈ pieces, (rowFlatten (T i)).rank * (columnFlatten (T i)).rank ≤ R) :
    1792 ^ t ≤ pieces.card ^ 2 * R := by
  apply crossing_cover_tradeoff t pieces (fun i => coefficientSupport (a i)) R cover
  intro i member
  rw [← rank_product_eq_dimensionProduct (certificates i member)]
  exact cap i member

/-- The sharp size-dependent mixed-support penalty transfers to the product
of the two physical cut ranks under the explicit spectral certificate. -/
theorem mixed_rank_product_bound {t : ℕ} {T : Tensor F t} {a : Label t → F}
    (certificate : SpectralCertificate t T a)
    (mixed : ContractionMixed.Mixed (coefficientSupport a)) :
    448 ^ t * (7 * (coefficientSupport a).card ^ 2 +
      36 * ((coefficientSupport a).card - 1)) ≤
      7 * ((rowFlatten T).rank * (columnFlatten T).rank) := by
  rw [rank_product_eq_dimensionProduct certificate]
  exact ContractionMixed.mixed_support_dimension_bound t (coefficientSupport a) mixed

/-- Equality in the mixed-rank penalty occurs exactly at two adjacent grades
with one grade represented by a single support label. -/
theorem mixed_rank_product_equality_iff {t : ℕ} {T : Tensor F t} {a : Label t → F}
    (certificate : SpectralCertificate t T a)
    (mixed : ContractionMixed.Mixed (coefficientSupport a)) :
    7 * ((rowFlatten T).rank * (columnFlatten T).rank) =
      448 ^ t * (7 * (coefficientSupport a).card ^ 2 +
        36 * ((coefficientSupport a).card - 1)) ↔
      ContractionMixed.AdjacentSingleton (coefficientSupport a) := by
  rw [rank_product_eq_dimensionProduct certificate]
  exact ContractionMixed.mixed_support_dimension_equality_iff t (coefficientSupport a) mixed

end Research.ContractionRankBridge

#print axioms Research.ContractionRankBridge.columnFlatten_eq_rowFlatten_swap
#print axioms Research.ContractionRankBridge.frequencySupport_frequency
#print axioms Research.ContractionRankBridge.decodeMode_encodeMode
#print axioms Research.ContractionRankBridge.decodeMode_injective
#print axioms Research.ContractionRankBridge.modeFiber_card
#print axioms Research.ContractionRankBridge.mode_card
#print axioms Research.ContractionRankBridge.nonzero_mode_count
#print axioms Research.ContractionRankBridge.diagonal_rank_count
#print axioms Research.ContractionRankBridge.rank_coefficientDiagonal
#print axioms Research.ContractionRankBridge.complement_support_sum
#print axioms Research.ContractionRankBridge.rank_complement_diagonal
#print axioms Research.ContractionRankBridge.rank_congruence_of_leftInverse
#print axioms Research.ContractionRankBridge.row_rank
#print axioms Research.ContractionRankBridge.column_rank
#print axioms Research.ContractionRankBridge.rank_product_eq_dimensionProduct
#print axioms Research.ContractionRankBridge.rank_product_support_bound
#print axioms Research.ContractionRankBridge.rank_cover_tradeoff

#print axioms Research.ContractionRankBridge.mixed_rank_product_bound
#print axioms Research.ContractionRankBridge.mixed_rank_product_equality_iff
