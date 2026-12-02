module
public import PNRecovery.Endpoint
public import Mathlib.Data.Finset.Max
@[expose] public section

/-! Every PN power is a translation on at most six intervals.
Author: Dom the Developer. The factors are supplied parameters of the partition. -/
namespace PNRecovery.SixIntervals
open PNRecovery.Endpoint

private def embed (q d z : ℕ) : ℕ := if z<q then z else z+d
private theorem embed_strict (q d x y : ℕ) : embed q d x<embed q d y ↔ x<y := by
  unfold embed
  split_ifs <;> omega

private theorem mod_add_large {L r z : ℕ} (hr : r<L) (hz : z<L) (h : L≤z+r) :
    (z+r)%L=z+r-L := by
  rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (by omega)]

private theorem rotation_translation {L r x y : ℕ} (hr : r<L) (hx : x<L) (hy : y<L)
    (hw : x<(L-r)%L ↔ y<(L-r)%L) : (x+r)%L+y=(y+r)%L+x := by
  by_cases hz : r=0
  · simp [hz,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,Nat.add_comm]
  · rw [Nat.mod_eq_of_lt (show L-r<L by omega)] at hw
    by_cases hxl : x+r<L
    · have hyl : y+r<L := by omega
      rw [Nat.mod_eq_of_lt hxl,Nat.mod_eq_of_lt hyl]
      omega
    · have hyl : L≤y+r := by omega
      rw [mod_add_large hr hx (by omega),mod_add_large hr hy hyl]
      omega

private theorem outer_rotation_translation {L q d r x y : ℕ}
    (hq : q<L) (hr : r<L) (hx : x<L) (hy : y<L)
    (hi : x<q ↔ y<q) (hw : x<(L-r)%L ↔ y<(L-r)%L)
    (hc : x<(q+L-r)%L ↔ y<(q+L-r)%L) :
    embed q d ((x+r)%L)+embed q d y=embed q d ((y+r)%L)+embed q d x := by
  by_cases hz : r=0
  · simp [hz,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,Nat.add_comm]
  · rw [Nat.mod_eq_of_lt (show L-r<L by omega)] at hw
    by_cases hrq : r≤q
    · have he : q+L-r=(q-r)+L := by omega
      rw [he,Nat.add_mod_right,Nat.mod_eq_of_lt (show q-r<L by omega)] at hc
      by_cases hxl : x+r<L
      · have hyl : y+r<L := by omega
        rw [Nat.mod_eq_of_lt hxl,Nat.mod_eq_of_lt hyl]
        unfold embed
        split_ifs <;> omega
      · have hyl : L≤y+r := by omega
        rw [mod_add_large hr hx (by omega),mod_add_large hr hy hyl]
        unfold embed
        split_ifs <;> omega
    · rw [Nat.mod_eq_of_lt (show q+L-r<L by omega)] at hc
      by_cases hxl : x+r<L
      · have hyl : y+r<L := by omega
        rw [Nat.mod_eq_of_lt hxl,Nat.mod_eq_of_lt hyl]
        unfold embed
        split_ifs <;> omega
      · have hyl : L≤y+r := by omega
        rw [mod_add_large hr hx (by omega),mod_add_large hr hy hyl]
        unfold embed
        split_ifs <;> omega

def breakpoints (p q k : ℕ) : Finset ℕ :=
  let L := outerLength p q
  let d := p-q
  let r := k%L
  let w := k%d
  [0,q,p,p*q,outerState p q ((L-r)%L),
    outerState p q ((q+L-r)%L),q+((d-w)%d)].toFinset

def SameCell (B : Finset ℕ) (x y : ℕ) : Prop := ∀ b∈B, (x<b ↔ y<b)

theorem breakpoint_count (p q k : ℕ) : (breakpoints p q k).card≤7 := by
  unfold breakpoints
  exact (List.toFinset_card_le _).trans (by decide)

private theorem embed_lt_N {p q z : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q<p) (hz : z<outerLength p q) : outerState p q z<p*q := by
  have hqN : q<p*q := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hq.pos
  have hdN : p-q≤p*q := (Nat.sub_le p q).trans (Nat.le_mul_of_pos_right p hq.pos)
  unfold outerState PnScaling.outerEmbed outerLength PnScaling.outerLength at *
  split_ifs <;> omega

theorem breakpoint_bounds {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q<p) (k b : ℕ) (hb : b∈breakpoints p q k) : b≤p*q := by
  have hL := PnScaling.outerLength_pos hp hq hqp
  have hd : 0<p-q := by omega
  have hpN : p<p*q := by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos
  have h₁ := embed_lt_N hp hq hqp (Nat.mod_lt (outerLength p q-k%outerLength p q) hL)
  have h₂ := embed_lt_N hp hq hqp (Nat.mod_lt (q+outerLength p q-k%outerLength p q) hL)
  have h₃ := Nat.mod_lt (p-q-k%(p-q)) hd
  simp only [breakpoints,List.mem_toFinset,List.mem_cons,List.mem_singleton] at hb
  omega

theorem zero_mem_breakpoints (p q k : ℕ) : 0∈breakpoints p q k := by simp [breakpoints]
theorem N_mem_breakpoints (p q k : ℕ) : p*q∈breakpoints p q k := by simp [breakpoints]

theorem power_translation_on_cell {p q x y : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q<p) (hx : x<p*q) (hy : y<p*q) (k : ℕ)
    (hc : SameCell (breakpoints p q k) x y) :
    (pn (p*q))^[k] x+y=(pn (p*q))^[k] y+x := by
  have hL := PnScaling.outerLength_pos hp hq hqp
  have hqL := PnScaling.outerLength_gt_q hp hq hqp
  have hd : 0<p-q := by omega
  let L := outerLength p q
  let d := p-q
  let r := k%L
  let w := k%d
  have hr : r<L := Nat.mod_lt _ hL
  have hw : w<d := Nat.mod_lt _ hd
  have hqcell : x<q ↔ y<q := hc q (by simp [breakpoints])
  have hpcell : x<p ↔ y<p := hc p (by simp [breakpoints])
  have hwrap : x<outerState p q ((L-r)%L) ↔ y<outerState p q ((L-r)%L) :=
    hc _ (by simp [breakpoints,L,r])
  have hcross : x<outerState p q ((q+L-r)%L) ↔ y<outerState p q ((q+L-r)%L) :=
    hc _ (by simp [breakpoints,L,r])
  have hinner : x<q+((d-w)%d) ↔ y<q+((d-w)%d) :=
    hc _ (by simp [breakpoints,d,w])
  rw [iterate_eq_iterateFrom,iterate_eq_iterateFrom,
    PnScaling.iterateFrom_closed_form hp hq hqp hx,
    PnScaling.iterateFrom_closed_form hp hq hqp hy]
  by_cases hxq : x<q
  · have hyq : y<q := hqcell.mp hxq
    rw [ite_eq_left hxq,ite_eq_left hyq]
    have hex : embed q d x=x := by simp [embed,hxq]
    have hey : embed q d y=y := by simp [embed,hyq]
    have hwrap' : x<(L-r)%L ↔ y<(L-r)%L := by
      change x<embed q d ((L-r)%L) ↔ y<embed q d ((L-r)%L) at hwrap
      rw [← hex,← hey,embed_strict,embed_strict] at hwrap
      exact hwrap
    have hcross' : x<(q+L-r)%L ↔ y<(q+L-r)%L := by
      change x<embed q d ((q+L-r)%L) ↔ y<embed q d ((q+L-r)%L) at hcross
      rw [← hex,← hey,embed_strict,embed_strict] at hcross
      exact hcross
    have h := outer_rotation_translation hqL hr (by omega : x<L) (by omega : y<L)
      hqcell hwrap' hcross' (d := d)
    rw [hex,hey] at h
    simpa only [embed,d,L,r,Nat.add_mod_mod,PnScaling.outerEmbed] using h
  · have hyq : ¬y<q := by omega
    rw [ite_eq_right hxq,ite_eq_right hyq]
    by_cases hxp : x<p
    · have hyp : y<p := hpcell.mp hxp
      rw [ite_eq_left hxp,ite_eq_left hyp]
      have hx' : x-q<d := by dsimp [d]; omega
      have hy' : y-q<d := by dsimp [d]; omega
      have hcut : x-q<(d-w)%d ↔ y-q<(d-w)%d := by omega
      have h := rotation_translation hw hx' hy' hcut
      simp only [d,w,Nat.add_mod_mod] at h
      omega
    · have hyp : ¬y<p := by omega
      rw [ite_eq_right hxp,ite_eq_right hyp]
      have hx' : x-d<L := by dsimp [L,d,outerLength,PnScaling.outerLength]; omega
      have hy' : y-d<L := by dsimp [L,d,outerLength,PnScaling.outerLength]; omega
      have hxq' : ¬x-d<q := by dsimp [d]; omega
      have hyq' : ¬y-d<q := by dsimp [d]; omega
      have hex : embed q d (x-d)=x := by
        simp only [embed,hxq',ite_false]; dsimp [d]; omega
      have hey : embed q d (y-d)=y := by
        simp only [embed,hyq',ite_false]; dsimp [d]; omega
      have hwrap' : x-d<(L-r)%L ↔ y-d<(L-r)%L := by
        change x<embed q d ((L-r)%L) ↔ y<embed q d ((L-r)%L) at hwrap
        rw [← hex,← hey,embed_strict,embed_strict] at hwrap
        exact hwrap
      have hcross' : x-d<(q+L-r)%L ↔ y-d<(q+L-r)%L := by
        change x<embed q d ((q+L-r)%L) ↔ y<embed q d ((q+L-r)%L) at hcross
        rw [← hex,← hey,embed_strict,embed_strict] at hcross
        exact hcross
      have h := outer_rotation_translation hqL hr hx' hy' (by omega) hwrap' hcross' (d := d)
      rw [hex,hey] at h
      simpa only [embed,d,L,r,Nat.add_mod_mod,PnScaling.outerEmbed] using h

def Consecutive (B : Finset ℕ) (a b : ℕ) : Prop := a∈B ∧ b∈B ∧ a<b ∧ ∀ c∈B, a<c → b≤c

theorem exists_consecutive_cell {B : Finset ℕ} {N x : ℕ}
    (hzero : 0∈B) (hN : N∈B) (hx : x<N) :
    ∃ a b, Consecutive B a b ∧ a≤x ∧ x<b := by
  let A := B.filter (fun z => z≤x)
  let C := B.filter (fun z => x<z)
  have hA : A.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨hzero,Nat.zero_le _⟩⟩
  have hC : C.Nonempty := ⟨N,Finset.mem_filter.mpr ⟨hN,hx⟩⟩
  let a := A.max' hA
  let b := C.min' hC
  have ha : a∈B ∧ a≤x := Finset.mem_filter.mp (Finset.max'_mem A hA)
  have hb : b∈B ∧ x<b := Finset.mem_filter.mp (Finset.min'_mem C hC)
  refine ⟨a,b,⟨ha.1,hb.1,by omega,?_⟩,ha.2,hb.2⟩
  intro c hc hac
  have hxc : x<c := by
    by_contra hn
    have hcA : c∈A := Finset.mem_filter.mpr ⟨hc,by omega⟩
    have hca : c≤a := Finset.le_max' A c hcA
    omega
  exact Finset.min'_le C c (Finset.mem_filter.mpr ⟨hc,hxc⟩)

theorem sameCell_of_consecutive {B : Finset ℕ} {a b x y : ℕ}
    (hc : Consecutive B a b) (hx : a≤x ∧ x<b) (hy : a≤y ∧ y<b) : SameCell B x y := by
  intro c hcin
  have hcut := hc.2.2.2 c hcin
  omega

theorem power_translation_between_breakpoints {p q a b x y : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q<p) (k : ℕ)
    (hc : Consecutive (breakpoints p q k) a b) (hx : a≤x ∧ x<b) (hy : a≤y ∧ y<b) :
    (pn (p*q))^[k] x+y=(pn (p*q))^[k] y+x := by
  have hb := breakpoint_bounds hp hq hqp k b hc.2.1
  exact power_translation_on_cell hp hq hqp (by omega) (by omega) k
    (sameCell_of_consecutive hc hx hy)

theorem power_eq_integer_translation {p q a b x : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q<p) (k : ℕ)
    (hc : Consecutive (breakpoints p q k) a b) (hx : a≤x ∧ x<b) :
    ((pn (p*q))^[k] x : ℤ)=(x : ℤ)+(((pn (p*q))^[k] a : ℤ)-(a : ℤ)) := by
  have h := power_translation_between_breakpoints hp hq hqp k hc hx
    (show a≤a ∧ a<b from ⟨le_rfl,hc.2.2.1⟩)
  have hi := congrArg (fun z : ℕ => (z : ℤ)) h
  push_cast at hi
  omega

theorem at_most_six_intervals (p q k : ℕ) : (breakpoints p q k).card-1≤6 := by
  have := breakpoint_count p q k
  omega

theorem six_interval_cover {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p) (k : ℕ) :
    ∃ labels : Finset ℕ, labels.card≤6 ∧ ∀ x, x<p*q → ∃ b∈labels, ∃ a,
      Consecutive (breakpoints p q k) a b ∧ a≤x ∧ x<b ∧
      ∀ y, a≤y → y<b → (pn (p*q))^[k] x+y=(pn (p*q))^[k] y+x := by
  refine ⟨(breakpoints p q k).erase 0,?_,?_⟩
  · rw [Finset.card_erase_of_mem (zero_mem_breakpoints p q k)]
    exact at_most_six_intervals p q k
  · intro x hx
    obtain ⟨a,b,hc,hax,hxb⟩ := exists_consecutive_cell
      (zero_mem_breakpoints p q k) (N_mem_breakpoints p q k) hx
    refine ⟨b,Finset.mem_erase.mpr ⟨by omega,hc.2.1⟩,a,hc,hax,hxb,?_⟩
    intro y hay hyb
    exact power_translation_between_breakpoints hp hq hqp k hc ⟨hax,hxb⟩ ⟨hay,hyb⟩

end PNRecovery.SixIntervals
