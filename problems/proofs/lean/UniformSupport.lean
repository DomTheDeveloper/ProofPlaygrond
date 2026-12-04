import Unbounded

/-! # Counting active transitions in the proper-factor iteration
Sequence by Kevin L. Schwartz and Christian N. K. Anderson.
Proof and formalization of the counting lemmas by Dom the Developer.
The uniform bound for unit equations is used in the accompanying written proof.
-/

namespace UniformSupport
open A362684Lifetimes

/-- Finite covers obtained by fixing one exponent at a time. -/
inductive Cover {α : Type*} (B : ℕ) : ℕ → Set α → Prop
  | leaf {s} : s.Subsingleton → Cover B 0 s
  | split {n s} (part : Fin B → Set α)
      (covers : ∀ x ∈ s, ∃ i, x ∈ part i)
      (child : ∀ i, Cover B n (part i)) : Cover B (n+1) s

theorem cover_bound {α : Type*} {B n : ℕ} {s : Set α} (h : Cover B n s) :
    ∃ E : Finset α, s ⊆ E ∧ E.card ≤ B^n := by
  classical
  induction h with
  | @leaf s h =>
    by_cases he : s.Nonempty
    · obtain ⟨x,hx⟩ := he
      exact ⟨{x}, fun y hy => by simpa using h hy hx, by simp⟩
    · exact ⟨∅, fun x hx => (he ⟨x,hx⟩).elim, by simp⟩
  | @split n s part covers child ih =>
    choose E incl bound using ih
    refine ⟨Finset.univ.biUnion E, ?_, ?_⟩
    · intro x hx
      obtain ⟨i,hi⟩ := covers x hx
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,incl i hi⟩
    · calc
        _ ≤ ∑ i : Fin B, (E i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin B, B^n := Finset.sum_le_sum (fun i _ => bound i)
        _ = _ := by simp [pow_succ, Nat.mul_comm]

/-- For an orbit active at depth b, any selected set of its earlier indices
whose sources lie in E has at most |E| members, even if the indices have gaps. -/
theorem count_visits {x b : ℕ} (active : 2 < step^[b] x)
    (I : Finset (Fin b)) (E : Finset ℕ)
    (supported : ∀ i ∈ I, step^[i.val] x ∈ E) : I.card ≤ E.card := by
  have allActive (k : ℕ) (hk : k ≤ b) : 2 < step^[k] x := by
    by_contra! h
    have ht := terminal_iterates h (b-k)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk] at ht
    omega
  have dec : StrictAnti (fun i : Fin b => step^[i.val] x) := by
    intro i j hij
    have chain (k : ℕ) (hk : i.val+k+1 ≤ b) :
        step^[i.val+k+1] x < step^[i.val] x := by
      induction k with
      | zero =>
        have ha := allActive i.val (by omega)
        simpa [Function.iterate_succ_apply'] using
          (lt_of_le_of_lt (step_le_sub_two ha) (by omega : step^[i.val] x-2 < step^[i.val] x))
      | succ k ih =>
        have ha := allActive (i.val+k+1) (by omega)
        have hs := step_le_sub_two ha
        have prev := ih (by omega)
        rw [show i.val+(k+1)+1 = (i.val+k+1)+1 by omega, Function.iterate_succ_apply']
        omega
    have lt : i.val < j.val := hij
    have hj := j.isLt
    have h := chain (j.val-i.val-1) (by omega)
    rwa [show i.val+(j.val-i.val-1)+1 = j.val by omega] at h
  exact Finset.card_le_card_of_injOn (fun i : Fin b => step^[i.val] x) supported dec.injective.injOn

/-- Indices of edges both of whose endpoints are supported on S. -/
def internal (x b : ℕ) (S : Finset ℕ) : Finset (Fin b) :=
  Finset.univ.filter fun i => (step^[i.val] x).primeFactors ⊆ S ∧
    (step^[i.val+1] x).primeFactors ⊆ S

/-- Under a uniform source bound (proved in writing using the unit equation
theorem), one witness beats every prime set of the given size simultaneously. -/
theorem unbounded_iff_uniform_escape (C : ℕ → ℕ)
    (bound : ∀ s (S : Finset ℕ), S.card ≤ s →
      ∃ E : Finset ℕ, E.card ≤ C s ∧ ∀ u, 2 < step u →
        u.primeFactors ⊆ S → (step u).primeFactors ⊆ S → u ∈ E) :
    UnboundedLifetimes ↔ ∀ k s : ℕ, ∃ b x : ℕ, k ≤ b ∧ 0 < x ∧
      2 < step^[b] x ∧ ∀ S : Finset ℕ, S.card ≤ s →
        k ≤ (Finset.univ \ internal x b S).card := by
  classical
  rw [unbounded_iff_active_at_every_depth]
  constructor
  · intro h k s
    let b := k + C s
    obtain ⟨x,hx,ha⟩ := h b
    refine ⟨b,x,by dsimp [b]; omega,hx,ha,?_⟩
    intro S hs
    obtain ⟨E,hE,hmem⟩ := bound s S hs
    have hc := count_visits ha (internal x b S) E (by
      intro i hi
      obtain ⟨_,h0,h1⟩ := Finset.mem_filter.mp hi
      have hh : 2 < step^[i.val+1] x := by
        by_contra! hstop
        have hlast := terminal_iterates hstop (b-(i.val+1))
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel i.isLt] at hlast
        omega
      rw [Function.iterate_succ_apply'] at h1 hh
      exact hmem _ hh h0 h1)
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    dsimp [b] at *
    omega
  · intro h k
    obtain ⟨b,x,hkb,hx,hb,_⟩ := h k 0
    refine ⟨x,hx,?_⟩
    by_contra! hstop
    have hlast := terminal_iterates hstop (b-k)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hkb] at hlast
    omega

#print axioms unbounded_iff_uniform_escape

#print axioms cover_bound
#print axioms count_visits
end UniformSupport
