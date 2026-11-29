import FactoringLean.Conditional
import FactoringAux.EngineGroup

/-! A constructive selector for the actual grouping lemma in the pinned factoring engine. -/
namespace FactoringLean.Grouping
open Finset Factoring.Aux FactoringLean.Conditional
variable {g K : ℕ}

abbrev Edge (g : ℕ) := Fin g × Fin g
abbrev Index (g K : ℕ) := (Fin K × (Option (Fin g) × Option (Fin g))) ⊕
    (Edge K × (Option (Edge g) × Option (Edge g)))

private def sizeTerm (γ : Fin K) : Option (Fin g) → Term g K
  | none => constant (-(g : ℤ))
  | some i => (indicator i γ).scale K

private def loadTerm (c : Fin g → Fin g → ℕ) (U : ℤ) (γ : Edge K) :
    Option (Edge g) → Term g K
  | none => constant (-(K : ℤ)*U)
  | some (i,j) => ((indicator i γ.1).times (indicator j γ.2)).scale ((K:ℤ)^3*c i j)

private def groupingTerms (c : Fin g → Fin g → ℕ) (P : ℕ) : Index g K → Term g K :=
  let U := totU c
  fun idx => match idx with
    | .inl (γ,i,j) => ((sizeTerm γ i).times (sizeTerm γ j)).scale (((g:ℤ)*P+1)^2)
    | .inr (γ,i,j) => ((loadTerm c U γ i).times (loadTerm c U γ j)).scale ((g:ℤ)^2)

private def sizeDev (f : Assignment g K) (γ : Fin K) : ℤ := (K:ℤ)*grpSize f γ-g
private def loadDev (c : Fin g → Fin g → ℕ) (f : Assignment g K) (e : Edge K) : ℤ :=
  (K:ℤ)*((K:ℤ)^2*grpY c f e.1 e.2-totU c)

def potential (c : Fin g → Fin g → ℕ) (P : ℕ) (f : Assignment g K) : ℤ :=
  ((g:ℤ)*P+1)^2*(∑ γ, sizeDev f γ ^ 2) +
    (g:ℤ)^2*(∑ e, loadDev c f e ^ 2)

private theorem sum_size (f : Assignment g K) (γ : Fin K) :
    ∑ i, (sizeTerm γ i).value f = sizeDev f γ := by
  rw [Fintype.sum_option]
  simp only [sizeTerm,value_constant,value_scale,value_indicator,← Finset.mul_sum]
  unfold sizeDev grpSize
  ring

private theorem sum_load (c : Fin g → Fin g → ℕ) (f : Assignment g K) (e : Edge K) :
    ∑ i, (loadTerm c (totU c) e i).value f = loadDev c f e := by
  rw [Fintype.sum_option]
  simp only [loadTerm,value_constant,value_scale,value_times,value_indicator]
  have h (v : Edge g) : (if f v.1=e.1 then (1:ℤ) else 0)*(if f v.2=e.2 then (1:ℤ) else 0) =
      ind2 f e.1 e.2 v := by unfold ind2; split_ifs <;> simp_all
  simp_rw [h,mul_assoc,← Finset.mul_sum]
  unfold loadDev grpY
  ring

private theorem sum_sq_terms {J : Type*} [Fintype J] (T : J → Term g K) (f : Assignment g K) (z : ℤ) :
    (∑ ij : J×J, (((T ij.1).times (T ij.2)).scale z).value f) = z*(∑ i, (T i).value f)^2 := by
  simp only [value_scale,value_times,← Finset.mul_sum,Fintype.sum_prod_type]
  rw [pow_two, Finset.sum_mul]

theorem compiled_potential (c : Fin g → Fin g → ℕ) (P : ℕ) (f : Assignment g K) :
    value (groupingTerms c P) f = potential c P f := by
  unfold value
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type (f := fun (x : Fin K × (Option (Fin g) × Option (Fin g))) =>
    (groupingTerms c P (Sum.inl x)).value f),Fintype.sum_prod_type (f := fun (x : Edge K ×
      (Option (Edge g) × Option (Edge g))) => (groupingTerms c P (Sum.inr x)).value f)]
  change (∑ γ : Fin K, ∑ ij : Option (Fin g) × Option (Fin g),
    (((sizeTerm γ ij.1).times (sizeTerm γ ij.2)).scale (((g:ℤ)*P+1)^2)).value f) +
    (∑ e : Edge K, ∑ ij : Option (Edge g) × Option (Edge g),
    (((loadTerm c (totU c) e ij.1).times (loadTerm c (totU c) e ij.2)).scale ((g:ℤ)^2)).value f) = _
  simp only [sum_sq_terms,sum_size,sum_load,potential,Finset.mul_sum]

/-- Each term in a squared edge deviation touches at most four vertices. -/
theorem term_count (g K : ℕ) : Fintype.card (Index g K) =
    K*(g+1)^2 + K^2*(g^2+1)^2 := by
  simp [Index,Edge,Fintype.card_option,Fintype.card_prod,Fintype.card_sum,pow_two]

private theorem below_implies_good (c : Fin g → Fin g → ℕ) (P : ℕ) (f : Assignment g K)
    (hg : 0 < g) (h : potential c P f < (g:ℤ)^2*((g:ℤ)*P+1)^2) :
    Good c P f := by
  let D := (g:ℤ)*P+1
  have hD : 0 < D := by dsimp [D]; positivity
  have hg' : (0:ℤ)<g := by exact_mod_cast hg
  have hs : ∀ γ, sizeDev f γ ^ 2 < (g:ℤ)^2 := by
    intro γ
    have hs := Finset.single_le_sum (f := fun j : Fin K => sizeDev f j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ γ)
    have hl : (0:ℤ) ≤ ∑ e : Edge K, loadDev c f e ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hh : D^2 * sizeDev f γ ^ 2 < D^2 * (g:ℤ)^2 := by
      unfold potential at h; dsimp [D]
      nlinarith only [h,mul_le_mul_of_nonneg_left hs (sq_nonneg ((g:ℤ)*P+1)),
        mul_nonneg (sq_nonneg (g:ℤ)) hl]
    exact lt_of_mul_lt_mul_left hh (sq_nonneg _)
  have hl : ∀ e, loadDev c f e ^ 2 < D^2 := by
    intro e
    have hl := Finset.single_le_sum (f := fun j : Edge K => loadDev c f j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ e)
    have hss : (0:ℤ) ≤ ∑ j, sizeDev f j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold potential at h
    have hh : (g:ℤ)^2*loadDev c f e ^ 2 < (g:ℤ)^2*D^2 := by
      dsimp [D]
      nlinarith only [h,mul_le_mul_of_nonneg_left hl (sq_nonneg (g:ℤ)),
        mul_nonneg (sq_nonneg ((g:ℤ)*P+1)) hss]
    exact lt_of_mul_lt_mul_left hh (sq_nonneg _)
  constructor
  · intro γ
    by_contra! h'
    have hdev : (g:ℤ) ≤ sizeDev f γ := by dsimp [sizeDev]; linarith
    exact (not_lt.mpr (pow_le_pow_left₀ hg'.le hdev 2)) (hs γ)
  · intro a b _
    by_contra! h'
    have hdev : D ≤ loadDev c f (a,b) := by
      dsimp [D,loadDev]
      have hed : (K:ℤ)*((K:ℤ)^2*grpY c f a b-totU c)=(K:ℤ)^3*grpY c f a b-K*totU c := by ring
      rw [hed]; omega
    exact (not_lt.mpr (pow_le_pow_left₀ hD.le hdev 2)) (hl (a,b))

/-- The upstream second-moment lemmas imply a strict bound on the initial conditional average. -/
private theorem mean_lt (hK : 2≤K) (c : Fin g → Fin g → ℕ) (hdiag : ∀ a, c a a=0)
    (hsym : ∀ a b, c a b=c b a) (P : ℕ) (hrow : ∀ a, ∑ b, c a b ≤ P) (hg : g=3*K^8) :
    (∑ f : Assignment g K, potential c P f) < ((g:ℤ)^2*((g:ℤ)*P+1)^2)*(K:ℤ)^g := by
  let D := (g:ℤ)*P+1
  let B := (K:ℤ)^g
  have hg4 : 4≤g := by have := Nat.pow_le_pow_left hK 8; rw [hg]; omega
  have hgpos : (0:ℤ)<g := by exact_mod_cast (show 0<g by omega)
  have hKz : (2:ℤ)≤K := by exact_mod_cast hK
  have hB : 0<B := by dsimp [B]; positivity
  have hD : 0<D := by dsimp [D]; positivity
  have hU := totU_le c P hrow
  have hsize : (∑ f : Assignment g K, ∑ γ, sizeDev f γ ^ 2) ≤ (g:ℤ)*B*(K:ℤ)^2 := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ _γ : Fin K, (g:ℤ)*(K:ℤ)^(g+1) :=
        Finset.sum_le_sum fun γ _ => sum_size_dev_sq (by omega) γ
      _ = _ := by simp [B,pow_succ]; ring
  have hload (e : Edge K) : (∑ f : Assignment g K, loadDev c f e ^ 2) ≤
      B*(K:ℤ)^4*(4*P*((g:ℤ)*P)) := by
    have hh := sum_dev_sq_le c hdiag hsym P hrow hg4 e.1 e.2
    simp only [loadDev,mul_pow,← Finset.mul_sum]
    calc
      _ ≤ (K:ℤ)^2*((K:ℤ)^(g+2)*(4*P*totU c)) := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
      _ ≤ (K:ℤ)^2*((K:ℤ)^(g+2)*(4*P*((g:ℤ)*P))) := by gcongr
      _ = _ := by dsimp [B]; rw [pow_add]; ring
  have hedge : (∑ f : Assignment g K, ∑ e : Edge K, loadDev c f e ^ 2) ≤
      B*(K:ℤ)^6*(4*P*((g:ℤ)*P)) := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ _e : Edge K, B*(K:ℤ)^4*(4*P*((g:ℤ)*P)) := Finset.sum_le_sum (fun e _ => hload e)
      _ = _ := by simp [Edge,Fintype.card_prod]; ring
  have hpoly : (K:ℤ)^2+4*(K:ℤ)^6 < g := by
    have h₂ : (K:ℤ)^2 ≤ (K:ℤ)^6 := pow_le_pow_right₀ (by omega) (by decide)
    have h₃ : (4:ℤ) ≤ (K:ℤ)^2 := by nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℤ)≤2) hKz 2]
    have hg' : (g:ℤ)=3*(K:ℤ)^8 := by exact_mod_cast hg
    nlinarith only [hg',h₂,mul_le_mul_of_nonneg_right h₃ (show 0 ≤ (K:ℤ)^6 by positivity),
      show (0:ℤ)<(K:ℤ)^6 by positivity]
  have hh : ((g:ℤ)*P)^2 ≤ D^2 := by dsimp [D]; nlinarith [show (0:ℤ)≤g*P by positivity]
  calc
    _ = D^2*(∑ f : Assignment g K, ∑ γ, sizeDev f γ^2) +
      (g:ℤ)^2*(∑ f : Assignment g K, ∑ e : Edge K, loadDev c f e^2) := by
        simp only [potential,D,Finset.sum_add_distrib,← Finset.mul_sum]
    _ ≤ D^2*((g:ℤ)*B*(K:ℤ)^2) + (g:ℤ)^2*(B*(K:ℤ)^6*(4*P*((g:ℤ)*P))) :=
        add_le_add (mul_le_mul_of_nonneg_left hsize (sq_nonneg _)) (mul_le_mul_of_nonneg_left hedge (sq_nonneg _))
    _ ≤ D^2*(g:ℤ)*B*((K:ℤ)^2+4*(K:ℤ)^6) := by
      nlinarith only [mul_le_mul_of_nonneg_left hh (show 0≤4*(g:ℤ)*B*(K:ℤ)^6 by positivity)]
    _ < _ := by
      have he := mul_lt_mul_of_pos_left hpoly (show 0<D^2*(g:ℤ)*B by positivity)
      dsimp [D,B] at he ⊢; nlinarith only [he]

/-- A deterministic function of the network and the public parameters.
The executable selector only sums over the explicit term index and single colors. -/
def select (c : Fin g → Fin g → ℕ) (P : ℕ) (hK : 2≤K) : Assignment g K :=
  minimize (groupingTerms c P) ⟨0,by omega⟩

theorem select_good (hK : 2≤K) (c : Fin g → Fin g → ℕ) (hdiag : ∀ a, c a a=0)
    (hsym : ∀ a b, c a b=c b a) (P : ℕ) (hrow : ∀ a, ∑ b, c a b ≤ P) (hg : g=3*K^8) :
    Good c P (select c P hK) := by
  apply below_implies_good _ _ _ (by rw [hg]; positivity)
  rw [← compiled_potential]
  apply minimize_below
  simp_rw [compiled_potential]
  exact mean_lt hK c hdiag hsym P hrow hg

/-- Executable entry point that materializes the selected assignment once. -/
def buildSelection (c : Fin g → Fin g → ℕ) (P : ℕ) (hK : 2≤K) : Selection g K :=
  materialize (groupingTerms c P) ⟨0,by omega⟩ (fun _ => ⟨0,by omega⟩) (List.finRange g)

theorem buildSelection_spec (c : Fin g → Fin g → ℕ) (P : ℕ) (hK : 2≤K) :
    buildSelection c P hK = ⟨select c P hK, 2*K*g⟩ := by
  simp [buildSelection,select,minimize,materialize_eq]

end FactoringLean.Grouping
