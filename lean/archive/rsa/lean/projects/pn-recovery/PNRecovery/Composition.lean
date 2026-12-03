module
public import PNRecovery.SixIntervals
@[expose] public section

/-!
# At most nine intervals for the composition of two PN powers

The first power's seven candidate breakpoints already contain preimages of
the second partition's three fixed cuts. Only the three movable cuts require
new preimages. The resulting refinement is proved to carry the actual
composition by translations. A separate theorem supplies a canonical
six-interval partition of the resulting power; no merging implementation or
factor acquisition algorithm is asserted.

Author: Dom the Developer
-/
namespace PNRecovery.Composition
open PNRecovery.Endpoint PNRecovery.SixIntervals

theorem forward_iterate_lt {p q x : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q<p) (hx : x<p*q) (k : ℕ) : (pn (p*q))^[k] x<p*q := by
  cases k with
  | zero => exact hx
  | succ k => rw [Function.iterate_succ_apply']; exact pn_lt hp hq hqp

theorem backward_iterate_lt {p q x : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hx : x<p*q) (k : ℕ) : (pnBackward (p*q))^[k] x<p*q := by
  cases k with
  | zero => exact hx
  | succ k =>
    rw [Function.iterate_succ_apply']
    exact Nat.mod_lt _ (Nat.mul_pos hp.pos hq.pos)

theorem backward_iterate_forward {p q x : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q<p) (hx : x<p*q) (k : ℕ) :
    (pnBackward (p*q))^[k] ((pn (p*q))^[k] x)=x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply',
      backward_forward hp hq hqp (forward_iterate_lt hp hq hqp hx k),ih]

private theorem cancel_rotation {M a : ℕ} (hM : 0<M) (ha : a<M) (k : ℕ) :
    (((a+M-k%M)%M)+k)%M=a := by
  have hr := Nat.mod_lt k hM
  have he : a+M-k%M+k%M=a+M := by omega
  calc
    _ = ((a+M-k%M)+k%M)%M := by rw [Nat.mod_add_mod,Nat.add_mod_mod]
    _ = (a+M)%M := by rw [he]
    _ = a := by rw [Nat.add_mod_right,Nat.mod_eq_of_lt ha]

private theorem outerState_lt {p q z : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q<p) (hz : z<outerLength p q) : outerState p q z<p*q := by
  have he := orbit_forward hp hq hqp z
  rw [Nat.mod_eq_of_lt hz] at he
  rw [← he]
  exact orbit_lt hp hq hqp z

theorem preimage_zero_mem {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q<p) (k : ℕ) : (pnBackward (p*q))^[k] 0∈breakpoints p q k := by
  rw [orbit_backward hp hq hqp]
  simp [breakpoints]

theorem preimage_q {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p) (k : ℕ) :
    (pnBackward (p*q))^[k] q=q+((p-q-k%(p-q))%(p-q)) := by
  have hd : 0<p-q := by omega
  let z := (p-q-k%(p-q))%(p-q)
  have hz : z<p-q := Nat.mod_lt _ hd
  have hpN : p<p*q := by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos
  have hstate : q+z<p*q := by omega
  have hcancel : (z+k)%(p-q)=0 := by
    simpa [z] using cancel_rotation hd (show 0<p-q from hd) k
  have hf : (pn (p*q))^[k] (q+z)=q := by
    rw [iterate_eq_iterateFrom,PnScaling.iterateFrom_inner_coordinate hp hq hqp hz k,hcancel]
    omega
  calc
    _ = (pnBackward (p*q))^[k] ((pn (p*q))^[k] (q+z)) := congrArg _ hf.symm
    _ = q+z := backward_iterate_forward hp hq hqp hstate k

theorem preimage_p {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p) (k : ℕ) :
    (pnBackward (p*q))^[k] p=
      outerState p q ((q+outerLength p q-k%outerLength p q)%outerLength p q) := by
  have hL := PnScaling.outerLength_pos hp hq hqp
  have hqL := PnScaling.outerLength_gt_q hp hq hqp
  let z := (q+outerLength p q-k%outerLength p q)%outerLength p q
  have hz : z<outerLength p q := Nat.mod_lt _ hL
  have hcancel : (z+k)%outerLength p q=q := cancel_rotation hL hqL k
  have hf : (pn (p*q))^[k] (outerState p q z)=p := by
    rw [iterate_eq_iterateFrom,PnScaling.iterateFrom_outer_coordinate hp hq hqp hz k,hcancel]
    unfold PnScaling.outerEmbed
    rw [ite_eq_right (by omega)]
    omega
  calc
    _ = (pnBackward (p*q))^[k] ((pn (p*q))^[k] (outerState p q z)) := congrArg _ hf.symm
    _ = outerState p q z := backward_iterate_forward hp hq hqp (outerState_lt hp hq hqp hz) k

def movableCuts (p q k : ℕ) : List ℕ :=
  let L := outerLength p q
  let d := p-q
  [outerState p q ((L-k%L)%L),outerState p q ((q+L-k%L)%L),q+((d-k%d)%d)]

def refinement (p q k l : ℕ) : Finset ℕ :=
  breakpoints p q k ∪ ((movableCuts p q l).map ((pnBackward (p*q))^[k])).toFinset

theorem refinement_count (p q k l : ℕ) : (refinement p q k l).card≤10 := by
  have hthree : (((movableCuts p q l).map ((pnBackward (p*q))^[k])).toFinset).card≤3 :=
    (List.toFinset_card_le _).trans (by simp [movableCuts])
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (breakpoint_count p q k) hthree)

theorem base_subset_refinement (p q k l : ℕ) : breakpoints p q k ⊆ refinement p q k l :=
  Finset.subset_union_left

theorem preimage_cut_mem {p q b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q<p) (k l : ℕ) (hb : b∈breakpoints p q l) (hbN : b<p*q) :
    (pnBackward (p*q))^[k] b∈refinement p q k l := by
  simp [breakpoints] at hb
  rcases hb with hb | hb | hb | hb | hb | hb | hb
  all_goals subst b
  · exact base_subset_refinement p q k l (preimage_zero_mem hp hq hqp k)
  · apply base_subset_refinement p q k l
    rw [preimage_q hp hq hqp]
    simp [breakpoints]
  · apply base_subset_refinement p q k l
    rw [preimage_p hp hq hqp]
    simp [breakpoints]
  · omega
  · simp [refinement,movableCuts]
  · simp [refinement,movableCuts]
  · simp [refinement,movableCuts]

private theorem movable_cut_lt {p q b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q<p) (l : ℕ) (hb : b∈movableCuts p q l) : b<p*q := by
  have hL := PnScaling.outerLength_pos hp hq hqp
  have hd : 0<p-q := by omega
  have hpN : p<p*q := by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos
  simp [movableCuts] at hb
  rcases hb with rfl | rfl | rfl
  · exact outerState_lt hp hq hqp (Nat.mod_lt _ hL)
  · exact outerState_lt hp hq hqp (Nat.mod_lt _ hL)
  · have := Nat.mod_lt (p-q-l%(p-q)) hd
    omega

theorem refinement_bounds {p q b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q<p) (k l : ℕ) (hb : b∈refinement p q k l) : b≤p*q := by
  rcases Finset.mem_union.mp hb with hb | hb
  · exact breakpoint_bounds hp hq hqp k b hb
  · rcases List.mem_map.mp (List.mem_toFinset.mp hb) with ⟨z,hz,rfl⟩
    exact (backward_iterate_lt hp hq (movable_cut_lt hp hq hqp l hz) k).le

theorem zero_mem_refinement (p q k l : ℕ) : 0∈refinement p q k l :=
  base_subset_refinement p q k l (zero_mem_breakpoints p q k)

theorem N_mem_refinement (p q k l : ℕ) : p*q∈refinement p q k l :=
  base_subset_refinement p q k l (N_mem_breakpoints p q k)

private theorem sameCell_between {C : Finset ℕ} {x y z : ℕ}
    (hc : SameCell C x y) (hxz : x≤z) (hzy : z≤y) : SameCell C x z := by
  intro b hb
  have := hc b hb
  omega

/-- A threshold cannot be crossed inside a translation cell without crossing
its inverse image. The intermediate integer is constructed explicitly. -/
private theorem transfer_less {N x y b : ℕ} {F H : ℕ → ℕ} {C : Finset ℕ}
    (hx : x<N) (hy : y<N) (hc : SameCell C x y) (hb : H b∈C)
    (hinv : ∀ z, z<N → H (F z)=z)
    (htrans : ∀ u v, u<N → v<N → SameCell C u v → F u+v=F v+u)
    (hxb : F x<b) : F y<b := by
  by_contra hfail
  have hxy := htrans x y hx hy hc
  let z := x+(b-F x)
  have hxz : x<z := by dsimp [z]; omega
  have hzy : z≤y := by dsimp [z]; omega
  have hzN : z<N := lt_of_le_of_lt hzy hy
  have hcz := sameCell_between hc hxz.le hzy
  have hline := htrans x z hx hzN hcz
  have hzdef : z=x+(b-F x) := rfl
  have hFz : F z=b := by omega
  have hHz : H b=z := by simpa [hFz] using hinv z hzN
  have hcut := hc (H b) hb
  rw [hHz] at hcut
  omega

/-- General transfer theorem for an integer translation partition refined by
preimages of the next partition's cuts. -/
theorem transfer_sameCell {N x y : ℕ} {F H : ℕ → ℕ} {B C : Finset ℕ}
    (hx : x<N) (hy : y<N) (hc : SameCell C x y)
    (hbound : ∀ z, z<N → F z<N)
    (hinv : ∀ z, z<N → H (F z)=z)
    (htrans : ∀ u v, u<N → v<N → SameCell C u v → F u+v=F v+u)
    (hpre : ∀ b∈B, b<N → H b∈C) : SameCell B (F x) (F y) := by
  intro b hb
  by_cases hbN : b<N
  · constructor
    · exact transfer_less hx hy hc (hpre b hb hbN) hinv htrans
    · exact transfer_less hy hx (fun c hc' => (hc c hc').symm)
        (hpre b hb hbN) hinv htrans
  · have hFx := hbound x hx
    have hFy := hbound y hy
    omega

/-- This is the actual composition, in execution order: first k, then l. -/
def composedPower (N k l x : ℕ) : ℕ := (pn N)^[l] ((pn N)^[k] x)

theorem composedPower_eq_iterate (N k l x : ℕ) :
    composedPower N k l x=(pn N)^[k+l] x := by
  rw [Nat.add_comm k l,Function.iterate_add_apply]
  rfl

theorem composition_translation_on_cell {p q x y : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q<p) (hx : x<p*q) (hy : y<p*q) (k l : ℕ)
    (hc : SameCell (refinement p q k l) x y) :
    composedPower (p*q) k l x+y=composedPower (p*q) k l y+x := by
  have hbase : ∀ u v, u<p*q → v<p*q → SameCell (refinement p q k l) u v →
      (pn (p*q))^[k] u+v=(pn (p*q))^[k] v+u := by
    intro u v hu hv huv
    exact power_translation_on_cell hp hq hqp hu hv k
      (fun b hb => huv b (base_subset_refinement p q k l hb))
  have hnext : SameCell (breakpoints p q l) ((pn (p*q))^[k] x) ((pn (p*q))^[k] y) :=
    transfer_sameCell hx hy hc
      (fun z hz => forward_iterate_lt hp hq hqp hz k)
      (fun z hz => backward_iterate_forward hp hq hqp hz k)
      hbase (fun b hb hbN => preimage_cut_mem hp hq hqp k l hb hbN)
  have hf := hbase x y hx hy hc
  have hg := power_translation_on_cell hp hq hqp
    (forward_iterate_lt hp hq hqp hx k) (forward_iterate_lt hp hq hqp hy k) l hnext
  unfold composedPower
  omega

theorem composition_translation_between_breakpoints {p q a b x y : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q<p) (k l : ℕ)
    (hc : Consecutive (refinement p q k l) a b) (hx : a≤x ∧ x<b) (hy : a≤y ∧ y<b) :
    composedPower (p*q) k l x+y=composedPower (p*q) k l y+x := by
  have hb := refinement_bounds hp hq hqp k l hc.2.1
  exact composition_translation_on_cell hp hq hqp (by omega) (by omega) k l
    (sameCell_of_consecutive hc hx hy)

theorem composition_eq_integer_translation {p q a b x : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q<p) (k l : ℕ)
    (hc : Consecutive (refinement p q k l) a b) (hx : a≤x ∧ x<b) :
    (composedPower (p*q) k l x : ℤ)=
      (x : ℤ)+((composedPower (p*q) k l a : ℤ)-(a : ℤ)) := by
  have h := composition_translation_between_breakpoints hp hq hqp k l hc hx
    (show a≤a ∧ a<b from ⟨le_rfl,hc.2.2.1⟩)
  have hi := congrArg (fun z : ℕ => (z : ℤ)) h
  push_cast at hi
  omega

/-- The actual composition has a certified refinement using at most nine
translation intervals, including full coverage of all original states. -/
theorem composition_nine_interval_cover {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q<p) (k l : ℕ) :
    ∃ labels : Finset ℕ, labels.card≤9 ∧ ∀ x, x<p*q → ∃ b∈labels, ∃ a,
      Consecutive (refinement p q k l) a b ∧ a≤x ∧ x<b ∧
      ∀ y, a≤y → y<b → composedPower (p*q) k l x+y=composedPower (p*q) k l y+x := by
  refine ⟨(refinement p q k l).erase 0,?_,?_⟩
  · rw [Finset.card_erase_of_mem (zero_mem_refinement p q k l)]
    have := refinement_count p q k l
    omega
  · intro x hx
    obtain ⟨a,b,hc,hax,hxb⟩ := exists_consecutive_cell
      (zero_mem_refinement p q k l) (N_mem_refinement p q k l) hx
    refine ⟨b,Finset.mem_erase.mpr ⟨by omega,hc.2.1⟩,a,hc,hax,hxb,?_⟩
    intro y hay hyb
    exact composition_translation_between_breakpoints hp hq hqp k l hc ⟨hax,hxb⟩ ⟨hay,hyb⟩

/-- The same composition admits the canonical partition with at most six
intervals. This is a mathematical repartition statement, not a merge-program proof. -/
theorem composition_canonical_six_interval_cover {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q<p) (k l : ℕ) :
    ∃ labels : Finset ℕ, labels.card≤6 ∧ ∀ x, x<p*q → ∃ b∈labels, ∃ a,
      Consecutive (breakpoints p q (k+l)) a b ∧ a≤x ∧ x<b ∧
      ∀ y, a≤y → y<b → composedPower (p*q) k l x+y=composedPower (p*q) k l y+x := by
  simpa only [composedPower_eq_iterate] using six_interval_cover hp hq hqp (k+l)

end PNRecovery.Composition
