import ConstructiveRecovery
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-! A product-only first-checkpoint construction over all integer ratio intervals. -/
namespace Antiprime.AllSemiprimes
open Antiprime.SparseTree
open Antiprime.FirstCheckpointCover (scan)

def cut (N : ℕ) : ℕ := Nat.nthRoot 3 (N-1) + 1
def cap (N : ℕ) : ℕ := max (cut N) (ConstructiveRecovery.publicCap N)
def unit (j : ℕ) : Cell := ⟨1,j,1,j+1⟩
def symmetricTest (K : ℕ) (s : Cell) : Bool :=
  decide (s.a*s.c*(s.a+s.c)*(s.b*s.d*(s.b+s.d)) < K^2)
def unitMenu (K j : ℕ) : List Ray :=
  menu (unit j) (build K (symmetricTest K) (2*K+1) (unit j))
def rays (N : ℕ) : List Ray :=
  (List.range (cut N-1)).flatMap fun i => unitMenu (cap N) (i+1)

def candidate (N d : ℕ) : Option ℕ := if 1<d ∧ d<N ∧ d∣N then some d else none
def trial (N : ℕ) : Option ℕ := (List.range (cut N+1)).findSome? (candidate N)
def solve (N : ℕ) : Option ℕ := (trial N).orElse fun _ => scan N (rays N)

private theorem trial_sound {N g : ℕ} (hh : trial N=some g) : 1<g ∧ g<N ∧ g∣N := by
  obtain ⟨d,_,h⟩ := List.exists_of_findSome?_eq_some hh
  unfold candidate at h
  split at h
  next hx => cases h; exact hx
  next => contradiction

theorem solve_sound {N g : ℕ} (hit : solve N=some g) : 1<g ∧ g<N ∧ g∣N := by
  unfold solve at hit
  cases h : trial N with
  | none => exact FirstCheckpointCover.scan_sound (by simpa [h] using hit)
  | some f =>
    have eq : f=g := by simpa [h] using hit
    exact eq ▸ trial_sound h

theorem cut_bounds {N : ℕ} (hn : 4≤N) : N≤(cut N)^3 ∧ cut N<N := by
  have lo := Nat.lt_pow_nthRoot_add_one (by decide : 3≠0) (N-1)
  have h2 : 2≤N-1 := by omega
  have grow : N-1 < (N-1)^3 := by
    have a := Nat.mul_le_mul h2 h2
    have b := Nat.mul_le_mul_right (N-1) a
    nlinarith [b]
  have hi := (Nat.nthRoot_lt_iff (by decide : 3≠0)).mpr grow
  unfold cut
  omega

/-- The small-divisor stage or a terminal sparse cell returns a proper divisor
for every product with both factors greater than one. -/
theorem solve_complete {p q : ℕ} (hq : 1<q) (ord : q≤p) :
    ∃ g, solve (p*q)=some g ∧ 1<g ∧ g<p*q ∧ g∣p*q := by
  let N := p*q
  let T := cut N
  let K := cap N
  have hp := hq.trans_le ord
  have hn : 4≤N := Nat.mul_le_mul (by omega : 2≤p) (by omega : 2≤q)
  have qpos : 0<q := by omega
  have qN : q<N := by dsimp [N]; nlinarith [Nat.mul_le_mul_right q hp]
  obtain ⟨cover,smallT⟩ := cut_bounds hn
  obtain ⟨k2,cutoff,smallK⟩ := ConstructiveRecovery.publicCap_bounds hn
  have kt : T≤K := le_max_left ..
  have kc : ConstructiveRecovery.publicCap N≤K := le_max_right ..
  have kpos : 0<K := by omega
  have kn : K<N := max_lt smallT smallK
  have ck : Real.sqrt ((p:ℝ)*q)≤4*K := by
    have h' : Real.sqrt ((p:ℝ)*q) < 4*ConstructiveRecovery.publicCap N := by
      simpa [N] using cutoff
    exact h'.le.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast kc) (by norm_num))
  cases ht : trial N with
  | some g =>
    refine ⟨g,?_,trial_sound ht⟩
    change (trial N).orElse (fun _ => scan N (rays N))=some g
    simp [ht]
  | none =>
    have tq : T<q := by
      by_contra! h
      have mem : q∈List.range (cut N+1) := List.mem_range.mpr (by change q<T+1; omega)
      have dq : q∣N := dvd_mul_left q p
      have hit : (trial N).isSome := List.findSome?_isSome_iff.mpr
        ⟨q,mem,by simp [candidate,hq,qN,dq]⟩
      simp [ht] at hit
    have small : p<T*q := by
      have tpos : 0<T := by dsimp [T,cut]; omega
      have strictSq : T*T<q*q := Nat.mul_lt_mul_of_lt_of_le' tq tq.le tpos
      have strictCube : T^3 < (T*q)*q := by
        calc T^3 = T*(T*T) := by ring
             _ < T*(q*q) := Nat.mul_lt_mul_of_pos_left strictSq tpos
             _ = (T*q)*q := by ring
      exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt cover strictCube)
    let j := p/q
    have jpos : 1≤j := (Nat.le_div_iff_mul_le qpos).mpr (by simpa using ord)
    have jT : j<T := (Nat.div_lt_iff_lt_mul qpos).mpr small
    have g0 : Cell.Good K (unit j) := by
      constructor <;> simp [unit] <;> omega
    have target : (unit j).Covers p q := by
      constructor
      · simpa [unit,j] using Nat.div_mul_le_self p q
      · have h := Nat.lt_mul_div_succ p qpos
        simpa [unit,j,Nat.mul_comm q] using h.le
    obtain ⟨t,_,good,target,stop,memL,memR⟩ := covering_leaf K (symmetricTest K) p q
      (2*K+1) (unit j) g0 target (by omega)
    have lift {v : Ray} (mem : v∈unitMenu K j) : v∈rays N := by
      apply List.mem_flatMap.mpr
      refine ⟨j-1,List.mem_range.mpr (by change j-1<T-1; omega),?_⟩
      simpa [Nat.sub_add_cancel jpos] using mem
    have gate : K^2≤t.a*t.c*(t.a+t.c)*(t.b*t.d*(t.b+t.d)) ∨ K≤t.product := by
      rcases stop with h | h
      · exact Or.inr h
      · exact Or.inl (by simpa [symmetricTest] using h)
    have qp : (0:ℝ)<q := by exact_mod_cast qpos
    have lo : (t.b:ℝ)≤t.a*((p:ℝ)/q) := by
      rw [←mul_div_assoc]
      exact (le_div_iff₀ qp).mpr (by exact_mod_cast target.1)
    have hi : (t.c:ℝ)*((p:ℝ)/q)≤t.d := by
      rw [←mul_div_assoc]
      exact (div_le_iff₀ qp).mpr (by exact_mod_cast target.2)
    have hlocal := SparseCells.terminal_bound_symmetric good.ha good.hc good.hb good.hd kpos good.det gate lo hi
    obtain ⟨g,hit,proper⟩ := ConstructiveRecovery.scan_of_normalized_bound hp hq kpos kn ck good
      (lift memL) (lift memR) hlocal
    refine ⟨g,?_,proper⟩
    change (trial N).orElse (fun _ => scan N (rays N))=some g
    simpa [ht] using hit


/-- Return the larger factor first and the smaller factor second. -/
def getPairs (N : ℕ) : Option (ℕ × ℕ) := (solve N).map fun g =>
  (max g (N/g), min g (N/g))

theorem getPairs_complete {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : q≤p) :
    getPairs (p*q)=some (p,q) := by
  obtain ⟨g,hit,hg,hn,hd⟩ := solve_complete hq.one_lt ord
  have alternatives : g=p ∨ g=q := by
    by_cases hpg : p ∣ g
    · obtain ⟨v,rfl⟩ := hpg
      have hv : v ∣ q := Nat.dvd_of_mul_dvd_mul_left hp.pos hd
      rcases (Nat.dvd_prime hq).mp hv with rfl | rfl
      · simp
      · omega
    · have hcop := (hp.coprime_iff_not_dvd.mpr hpg).symm
      exact Or.inr (((Nat.dvd_prime hq).mp (hcop.dvd_of_dvd_mul_left hd)).resolve_left (by omega))
  rcases alternatives with rfl | rfl
  · simp [getPairs,hit,hp.ne_zero, max_eq_left ord, min_eq_right ord]
  · simp [getPairs,hit,hq.ne_zero, max_eq_right ord, min_eq_left ord]

end Antiprime.AllSemiprimes
