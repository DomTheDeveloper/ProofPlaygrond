module

public import GcdBlocks

/-! The recursive Abbott–Hanson–Sauer construction for three petals.
The ten triples on six vertices come from the hemi-icosahedron. -/

@[expose] public section
namespace SunflowerResearch

open scoped Classical
noncomputable section

def exactlyTwo (a b c : Prop) : Prop :=
  (a ∧ b ∧ ¬c) ∨ (a ∧ c ∧ ¬b) ∨ (b ∧ c ∧ ¬a)

def face (i : Fin 10) : Finset (Fin 6) :=
  match i.val with
  | 0 => {0,1,5} | 1 => {0,1,3}
  | 2 => {1,2,5} | 3 => {1,2,4}
  | 4 => {2,3,5} | 5 => {2,3,0}
  | 6 => {3,4,5} | 7 => {3,4,1}
  | 8 => {4,0,5} | _ => {4,0,2}

private theorem card_face : ∀ i, (face i).card = 3 := by decide

private theorem faces_meet : ∀ i j, ∃ p, p ∈ face i ∧ p ∈ face j := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem faces_separate : ∀ i j k, (∀ p, ¬ exactlyTwo (p ∈ face i) (p ∈ face j)
    (p ∈ face k)) → i = j ∧ j = k := by
  unfold exactlyTwo
  decide

structure Family where
  V : Type
  I : Type
  [finiteV : Fintype V]
  [finiteI : Fintype I]
  edge : I → Finset V

attribute [instance] Family.finiteV Family.finiteI

def Meets (D : Family) : Prop := ∀ i j, ∃ x, x ∈ D.edge i ∧ x ∈ D.edge j

def Separates (D : Family) : Prop := ∀ i j k,
  (∀ x, ¬ exactlyTwo (x ∈ D.edge i) (x ∈ D.edge j) (x ∈ D.edge k)) → i = j ∧ j = k

def Family.fiber (D : Family) (w : (i : Fin 10) × (↥(face i) → D.I)) (p : Fin 6) :
    Finset D.V :=
  if hp : p ∈ face w.1 then D.edge (w.2 ⟨p, hp⟩) else ∅

def Family.expand (D : Family) : Family where
  V := (_ : Fin 6) × D.V
  I := (i : Fin 10) × (↥(face i) → D.I)
  edge w := (face w.1).sigma (D.fiber w)

@[simp] private theorem expand_mem_of_mem (D : Family) (w : D.expand.I)
    {p : Fin 6} (hp : p ∈ face w.1) (x : D.V) :
    (⟨p,x⟩ : D.expand.V) ∈ D.expand.edge w ↔ x ∈ D.edge (w.2 ⟨p,hp⟩) := by
  change (⟨p,x⟩ : Σ _ : Fin 6, D.V) ∈ (face w.1).sigma (D.fiber w) ↔ _
  rw [Finset.mem_sigma]
  simp [Family.fiber, hp]

private theorem expand_not_mem (D : Family) (w : D.expand.I)
    {p : Fin 6} (hp : p ∉ face w.1) (x : D.V) :
    (⟨p,x⟩ : D.expand.V) ∉ D.expand.edge w := by
  change (⟨p,x⟩ : Σ _ : Fin 6, D.V) ∉ (face w.1).sigma (D.fiber w)
  exact fun h => hp (Finset.mem_sigma.mp h).1

theorem expand_meets {D : Family} (hm : Meets D) : Meets D.expand := by
  intro a b
  obtain ⟨p, ha, hb⟩ := faces_meet a.1 b.1
  obtain ⟨x, hx, hy⟩ := hm (a.2 ⟨p,ha⟩) (b.2 ⟨p,hb⟩)
  exact ⟨⟨p,x⟩, (expand_mem_of_mem D a ha x).2 hx, (expand_mem_of_mem D b hb x).2 hy⟩

private theorem lift_two {D : Family} (hm : Meets D) (a b c : D.expand.I) (p : Fin 6)
    (h : exactlyTwo (p ∈ face a.1) (p ∈ face b.1) (p ∈ face c.1)) :
    ∃ x, exactlyTwo (x ∈ D.expand.edge a) (x ∈ D.expand.edge b) (x ∈ D.expand.edge c) := by
  rcases h with ⟨ha,hb,hc⟩ | ⟨ha,hc,hb⟩ | ⟨hb,hc,ha⟩
  · obtain ⟨x, hx, hy⟩ := hm (a.2 ⟨p,ha⟩) (b.2 ⟨p,hb⟩)
    exact ⟨⟨p,x⟩, Or.inl ⟨(expand_mem_of_mem D a ha x).2 hx,
      (expand_mem_of_mem D b hb x).2 hy, expand_not_mem D c hc x⟩⟩
  · obtain ⟨x, hx, hy⟩ := hm (a.2 ⟨p,ha⟩) (c.2 ⟨p,hc⟩)
    exact ⟨⟨p,x⟩, Or.inr (Or.inl ⟨(expand_mem_of_mem D a ha x).2 hx,
      (expand_mem_of_mem D c hc x).2 hy, expand_not_mem D b hb x⟩)⟩
  · obtain ⟨x, hx, hy⟩ := hm (b.2 ⟨p,hb⟩) (c.2 ⟨p,hc⟩)
    exact ⟨⟨p,x⟩, Or.inr (Or.inr ⟨(expand_mem_of_mem D b hb x).2 hx,
      (expand_mem_of_mem D c hc x).2 hy, expand_not_mem D a ha x⟩)⟩

theorem expand_separates {D : Family} (hm : Meets D) (hs : Separates D) :
    Separates D.expand := by
  rintro ⟨i,a⟩ ⟨j,b⟩ ⟨k,c⟩ h
  obtain ⟨rfl, rfl⟩ := faces_separate i j k (fun p hp => by
    obtain ⟨x, hx⟩ := lift_two hm ⟨i,a⟩ ⟨j,b⟩ ⟨k,c⟩ p hp
    exact h x hx)
  have inner (u : ↥(face i)) : a u = b u ∧ b u = c u := by
    apply hs
    intro x
    have ha : (⟨u.val,x⟩ : D.expand.V) ∈ D.expand.edge ⟨i,a⟩ ↔ x ∈ D.edge (a u) :=
      expand_mem_of_mem D ⟨i,a⟩ u.property x
    have hb : (⟨u.val,x⟩ : D.expand.V) ∈ D.expand.edge ⟨i,b⟩ ↔ x ∈ D.edge (b u) :=
      expand_mem_of_mem D ⟨i,b⟩ u.property x
    have hc : (⟨u.val,x⟩ : D.expand.V) ∈ D.expand.edge ⟨i,c⟩ ↔ x ∈ D.edge (c u) :=
      expand_mem_of_mem D ⟨i,c⟩ u.property x
    intro ht
    apply h (⟨u.val,x⟩ : D.expand.V)
    rcases ht with ⟨xa,xb,xc⟩ | ⟨xa,xc,xb⟩ | ⟨xb,xc,xa⟩
    · exact Or.inl ⟨ha.mpr xa, hb.mpr xb, fun hd => xc (hc.mp hd)⟩
    · exact Or.inr (Or.inl ⟨ha.mpr xa, hc.mpr xc, fun hd => xb (hb.mp hd)⟩)
    · exact Or.inr (Or.inr ⟨hb.mpr xb, hc.mpr xc, fun hd => xa (ha.mp hd)⟩)
  have hab : a = b := funext fun u => (inner u).1
  have hbc : b = c := funext fun u => (inner u).2
  subst b
  subst c
  exact ⟨rfl, rfl⟩

private theorem expand_uniform {D : Family} {u : ℕ} (h : ∀ i, (D.edge i).card = u)
    (w : D.expand.I) : (D.expand.edge w).card = 3 * u := by
  change ((face w.1).sigma (D.fiber w)).card = _
  rw [Finset.card_sigma]
  calc
    _ = ∑ _p ∈ face w.1, u := Finset.sum_congr rfl fun p hp => by simp [Family.fiber, hp, h]
    _ = 3 * u := by simp [card_face]

private theorem expand_count (D : Family) :
    Fintype.card D.expand.I = 10 * (Fintype.card D.I) ^ 3 := by
  change Fintype.card ((i : Fin 10) × (↥(face i) → D.I)) = _
  simp [Fintype.card_sigma, card_face]

def seed : Family where
  V := Unit
  I := Unit
  edge _ := {()}

def tower : ℕ → Family
  | 0 => seed
  | n + 1 => (tower n).expand

def nodes : ℕ → ℕ
  | 0 => 0
  | n + 1 => 3 * nodes n + 1

theorem twice_nodes (n : ℕ) : 2 * nodes n + 1 = 3 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [nodes, pow_succ, ← ih]; omega

private theorem tower_props (n : ℕ) : Meets (tower n) ∧ Separates (tower n) ∧
    (∀ i, ((tower n).edge i).card = 3 ^ n) ∧ Fintype.card (tower n).I = 10 ^ nodes n := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ _; exact ⟨(), Finset.mem_singleton_self (), Finset.mem_singleton_self ()⟩
    · intro i j k _; exact ⟨@Subsingleton.elim Unit _ i j, @Subsingleton.elim Unit _ j k⟩
    · intro i; simp [tower, seed]
    · change Fintype.card Unit = 10 ^ 0; simp
  | succ n ih =>
    obtain ⟨hm, hs, hu, hq⟩ := ih
    refine ⟨expand_meets hm, expand_separates hm hs, ?_, ?_⟩
    · intro w
      rw [pow_succ]
      exact (expand_uniform hu w).trans (Nat.mul_comm _ _)
    · change Fintype.card (tower n).expand.I = _
      rw [expand_count, hq, nodes, pow_succ (10:ℕ) (3 * nodes n), Nat.mul_comm 3 (nodes n),
        pow_mul, Nat.mul_comm 10]

def members (D : Family) : Finset (Finset D.V) := Finset.univ.image D.edge

private theorem edge_inj {D : Family} (h : Separates D) : Function.Injective D.edge := by
  intro i j he
  exact (h i i j (fun x => by simp [he, exactlyTwo])).2

theorem members_free {D : Family} (h : Separates D) : ¬ GcdBlocks.HasSunflower 3 (members D) := by
  rintro ⟨f, hinj, hm, K, hK⟩
  have witness (i : Fin 3) : ∃ z, D.edge z = f i := by simpa [members] using hm i
  choose z hz using witness
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have heq := h (z 0) (z 1) (z 2) (fun x => by
    have a := Finset.ext_iff.mp (hK 0 1 h01) x
    have b := Finset.ext_iff.mp (hK 0 2 h02) x
    have c := Finset.ext_iff.mp (hK 1 2 h12) x
    simp only [Finset.mem_inter] at a b c
    simp only [hz, exactlyTwo]
    tauto)
  exact h01 (hinj ((hz 0).symm.trans ((congrArg D.edge heq.1).trans (hz 1))))

/-- An explicit sunflower-free family of rank 3^n with 10^((3^n−1)/2) members. -/
theorem tower_certificate (n : ℕ) :
    (members (tower n)).card = 10 ^ nodes n ∧
    (∀ E ∈ members (tower n), E.card = 3 ^ n) ∧
    ¬ GcdBlocks.HasSunflower 3 (members (tower n)) := by
  obtain ⟨_, hs, hu, hq⟩ := tower_props n
  refine ⟨?_, ?_, members_free hs⟩
  · rw [members, Finset.card_image_of_injective _ (edge_inj hs), Finset.card_univ, hq]
  · intro E hE
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hE
    exact hu i

end
end SunflowerResearch
