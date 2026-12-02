import Reverse.DegreeStructure
/-!
# Fixed-point-free finite pairing implies even Boolean weight

Author: Dom the Developer

The parity here is the actual recursive Boolean-cube parity used by
DegreeStructure, not an abstract parity assumption. No Mathlib is used.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ReverseRoutes.DegreeBridge

open ReverseRoutes.Degree

universe u v

def listParity {α : Type u} (A : α → Bool) : List α → Bool
  | [] => false
  | x :: xs => A x ^^ listParity A xs

theorem listParity_append {α : Type u} (A : α → Bool) (xs ys : List α) :
    listParity A (xs++ys) = (listParity A xs ^^ listParity A ys) := by
  induction xs with
  | nil => simp [listParity]
  | cons x xs ih => simp [listParity, ih]

theorem listParity_map {α : Type u} {β : Type v}
    (A : β → Bool) (f : α → β) (xs : List α) :
    listParity A (xs.map f) = listParity (fun x => A (f x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [listParity, ih]

theorem listParity_perm {α : Type u} (A : α → Bool)
    {xs ys : List α} (h : xs.Perm ys) : listParity A xs = listParity A ys := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [listParity, ih]
  | swap x y xs =>
      simp only [listParity]
      cases A x <;> cases A y <;> cases listParity A xs <;> rfl
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem list_invariant_parity {α : Type u} [DecidableEq α]
    (T : α → α) (A : α → Bool)
    (hi : ∀ x, T (T x) = x) (hf : ∀ x, T x ≠ x)
    (ha : ∀ x, A (T x) = A x)
    (xs : List α) (hn : xs.Nodup)
    (hc : ∀ x ∈ xs, T x ∈ xs) : listParity A xs = false := by
  have aux : ∀ m, ∀ ys : List α, ys.length ≤ m → ys.Nodup →
      (∀ x ∈ ys, T x ∈ ys) → listParity A ys = false := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro ys hlen hnodup hclosed
      cases ys with
      | nil => rfl
      | cons a tail =>
        obtain ⟨hna, hnt⟩ := List.nodup_cons.mp hnodup
        have hTa : T a ∈ tail := by
          have h := hclosed a (by simp)
          exact (List.mem_cons.mp h).resolve_left (hf a)
        have hsmall : (tail.erase (T a)).length < m := by
          have hle := List.length_erase_le (a := T a) (l := tail)
          simp only [List.length_cons] at hlen
          omega
        have hclosed' : ∀ x ∈ tail.erase (T a), T x ∈ tail.erase (T a) := by
          intro x hx
          obtain ⟨hxTa, hxt⟩ := hnt.mem_erase_iff.mp hx
          have hxa : x ≠ a := by
            intro he
            exact hna (he ▸ hxt)
          have hTxa : T x ≠ a := by
            intro he
            have h := congrArg T he
            rw [hi] at h
            exact hxTa h
          have hTxTa : T x ≠ T a := by
            intro he
            have h := congrArg T he
            rw [hi, hi] at h
            exact hxa h
          have hm := hclosed x (by simp [hxt])
          have ht : T x ∈ tail := (List.mem_cons.mp hm).resolve_left hTxa
          exact hnt.mem_erase_iff.mpr ⟨hTxTa, ht⟩
        have hr := ih _ hsmall (tail.erase (T a)) (Nat.le_refl _)
          (List.Nodup.erase _ hnt) hclosed'
        have hp := listParity_perm A (List.perm_cons_erase hTa)
        simp only [listParity] at hp ⊢
        rw [hp, hr, ha]
        cases A a <;> rfl
  exact aux xs.length xs (Nat.le_refl _) hn hc

def cubeList : (n : Nat) → List (Cube n)
  | 0 => [()]
  | n+1 => (cubeList n).map (fun x => (x,false)) ++
      (cubeList n).map (fun x => (x,true))

theorem cubeList_complete (n : Nat) (x : Cube n) : x ∈ cubeList n := by
  induction n with
  | zero => cases x; exact List.mem_cons_self
  | succ n ih =>
      rcases x with ⟨x,t⟩
      cases t
      · apply List.mem_append_left
        exact List.mem_map.mpr ⟨x, ih x, rfl⟩
      · apply List.mem_append_right
        exact List.mem_map.mpr ⟨x, ih x, rfl⟩

theorem nodup_map_of_injective {α : Type u} {β : Type v}
    (f : α → β) (hf : ∀ a b, f a = f b → a = b)
    (xs : List α) (hn : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      obtain ⟨hx, ht⟩ := List.nodup_cons.mp hn
      apply List.nodup_cons.mpr
      constructor
      · intro hm
        obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
        exact hx ((hf y x he) ▸ hy)
      · exact ih ht

theorem cubeList_nodup (n : Nat) : (cubeList n).Nodup := by
  induction n with
  | zero => exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | succ n ih =>
      apply List.nodup_append.mpr
      refine ⟨?_, ?_, ?_⟩
      · exact nodup_map_of_injective (fun x : Cube n => (x,false))
          (fun a b h => congrArg Prod.fst h) (cubeList n) ih
      · exact nodup_map_of_injective (fun x : Cube n => (x,true))
          (fun a b h => congrArg Prod.fst h) (cubeList n) ih
      · intro a ha b hb he
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
        have h := congrArg Prod.snd he
        cases h

theorem cubeList_parity (n : Nat) (A : Cube n → Bool) :
    listParity A (cubeList n) = parity n A := by
  induction n with
  | zero => simp [cubeList, listParity, parity]
  | succ n ih =>
      change listParity (fun x : Cube n × Bool => A x)
        ((cubeList n).map (fun x => (x,false)) ++
        (cubeList n).map (fun x => (x,true))) = _
      rw [listParity_append, listParity_map, listParity_map, ih, ih]
      rfl

private def cubeDecidableEq : (n : Nat) → DecidableEq (Cube n)
  | 0 => by change DecidableEq Unit; infer_instance
  | n+1 => by
      letI := cubeDecidableEq n
      change DecidableEq (Cube n × Bool)
      infer_instance

/-- An invariant Boolean function is even on any fixed-point-free involution. -/
theorem invariant_parity (n : Nat) (T : Cube n → Cube n) (A : Cube n → Bool)
    (hi : ∀ x, T (T x) = x) (hf : ∀ x, T x ≠ x)
    (ha : ∀ x, A (T x) = A x) : parity n A = false := by
  letI := cubeDecidableEq n
  rw [← cubeList_parity]
  exact list_invariant_parity T A hi hf ha (cubeList n) (cubeList_nodup n)
    (fun x _ => cubeList_complete n (T x))

theorem invariant_anf_rank_bound (n : Nat) (T : Cube n → Cube n)
    (A : Cube n → Bool) (hi : ∀ x, T (T x) = x) (hf : ∀ x, T x ≠ x)
    (ha : ∀ x, A (T x) = A x) : rank (anf n A) ≤ n := by
  exact even_weight_degree_bound A (invariant_parity n T A hi hf ha)

#print axioms listParity_append
#print axioms listParity_map
#print axioms listParity_perm
#print axioms list_invariant_parity
#print axioms cubeList_complete
#print axioms nodup_map_of_injective
#print axioms cubeList_nodup
#print axioms cubeList_parity
#print axioms invariant_parity
#print axioms invariant_anf_rank_bound

end ReverseRoutes.DegreeBridge
