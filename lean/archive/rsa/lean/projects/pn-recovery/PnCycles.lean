module
public import PnScaling
@[expose] public section

/-! Exact cyclic compression of the divisor-swap dynamics.
Author: Dom the Developer. Factor-dependent parameters are supplied. -/
namespace PnScaling

def outerLength (p q : ℕ) : ℕ := p*q-(p-q)
def outerEmbed (p q z : ℕ) : ℕ := if z<q then z else z+(p-q)

theorem outerLength_pos {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p) :
    0<outerLength p q := by
  have := sqrt_before_outer_wrap hp hq hqp
  unfold outerLength
  omega

theorem outerLength_gt_q {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p) :
    q<outerLength p q := by
  have := (sqrt_between_factors hp hq hqp).1
  have := sqrt_before_outer_wrap hp hq hqp
  unfold outerLength
  omega

theorem step_last {N : ℕ} (hN : 0<N) : step N (N-1)=0 := by
  have hlast : N-1+1=N := by omega
  simp [step,hlast,divisorSwap]

theorem orbit_outer_return {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p) :
    orbit (p*q) (outerLength p q)=0 := by
  have hLpos := outerLength_pos hp hq hqp
  have hqL := outerLength_gt_q hp hq hqp
  have hgapN : p-q≤p*q := le_trans (Nat.sub_le p q) (Nat.le_mul_of_pos_right p hq.pos)
  have hpred : outerLength p q-1+1=outerLength p q := by omega
  rw [← hpred,orbit]
  rw [orbit_prefix hp hq hqp _ (by unfold outerLength at *; omega)]
  rw [ite_eq_right (by omega)]
  have hsum : outerLength p q+(p-q)=p*q := Nat.sub_add_cancel hgapN
  have hvalue : outerLength p q-1+(p-q)=p*q-1 := by omega
  rw [hvalue,step_last (Nat.mul_pos hp.pos hq.pos)]

theorem orbit_add_return {N L : ℕ} (hreturn : orbit N L=0) (t : ℕ) :
    orbit N (t+L)=orbit N t := by
  induction t with
  | zero => simpa [orbit] using hreturn
  | succ t ih => rw [show t+1+L=(t+L)+1 by omega,orbit,ih,orbit]

theorem orbit_add_mul_return {N L : ℕ} (hreturn : orbit N L=0) (t k : ℕ) :
    orbit N (t+L*k)=orbit N t := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,orbit_add_return hreturn,ih]

theorem orbit_mod_return {N L : ℕ} (hreturn : orbit N L=0) (t : ℕ) :
    orbit N t=orbit N (t%L) := by
  conv_lhs => rw [← Nat.mod_add_div t L]
  exact orbit_add_mul_return hreturn (t%L) (t/L)

theorem orbit_closed_form {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p) (t : ℕ) :
    orbit (p*q) t=outerEmbed p q (t%outerLength p q) := by
  rw [orbit_mod_return (orbit_outer_return hp hq hqp)]
  exact orbit_prefix hp hq hqp _ (Nat.mod_lt _ (outerLength_pos hp hq hqp))

theorem outerEmbed_eq_zero_iff {p q z : ℕ} (hq : 0<q) : outerEmbed p q z=0 ↔ z=0 := by
  unfold outerEmbed
  split_ifs with hz
  · rfl
  · constructor <;> intro h <;> omega

theorem orbit_eq_zero_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p) (t : ℕ) :
    orbit (p*q) t=0 ↔ outerLength p q∣t := by
  rw [orbit_closed_form hp hq hqp t,outerEmbed_eq_zero_iff hq.pos]
  exact Nat.dvd_iff_mod_eq_zero.symm

theorem outerLength_le_positive_return {p q t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q<p) (ht : 0<t) (hreturn : orbit (p*q) t=0) : outerLength p q≤t := by
  exact Nat.le_of_dvd ht ((orbit_eq_zero_iff hp hq hqp t).mp hreturn)

theorem orbit_periodic {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p) (t : ℕ) :
    orbit (p*q) (t+outerLength p q)=orbit (p*q) t :=
  orbit_add_return (orbit_outer_return hp hq hqp) t

theorem gap_from_outerLength {p q : ℕ} (_hp : p.Prime) (hq : q.Prime) :
    p*q-outerLength p q=p-q := by
  have hgapN : p-q≤p*q := le_trans (Nat.sub_le p q) (Nat.le_mul_of_pos_right p hq.pos)
  simp [outerLength,Nat.sub_sub_self hgapN]

def iterateFrom (N x : ℕ) : ℕ → ℕ
  | 0 => x
  | t+1 => step N (iterateFrom N x t)

theorem iterateFrom_zero (N t : ℕ) : iterateFrom N 0 t=orbit N t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [iterateFrom,orbit,ih]

theorem divisorSwap_at_p {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    divisorSwap (p*q) p=q := by
  simpa [Nat.mul_comm] using divisorSwap_at_q hq hp

theorem step_inner_coordinate {p q z : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q<p) (hz : z<p-q) : step (p*q) (q+z)=q+((z+1)%(p-q)) := by
  have hpN : p<p*q := by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos
  have hnext : q+z+1<p*q := by omega
  unfold step
  rw [Nat.mod_eq_of_lt hnext]
  by_cases hbefore : z+1<p-q
  · rw [Nat.mod_eq_of_lt hbefore,divisorSwap_fixed hp hq (by omega) (by omega)]
    omega
  · have hend : z+1=p-q := by omega
    have hstate : q+z+1=p := by omega
    rw [hend,Nat.mod_self,Nat.add_zero,hstate,divisorSwap_at_p hp hq]
    simp

theorem iterateFrom_inner_coordinate {p q z : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q<p) (hz : z<p-q) (t : ℕ) :
    iterateFrom (p*q) (q+z) t=q+((z+t)%(p-q)) := by
  have hd : 0<p-q := by omega
  induction t with
  | zero => simp [iterateFrom,Nat.mod_eq_of_lt hz]
  | succ t ih =>
    rw [iterateFrom,ih,step_inner_coordinate hp hq hqp (Nat.mod_lt _ hd)]
    simp [Nat.mod_add_mod,Nat.add_assoc]

theorem step_outer_coordinate {p q z : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q<p) (hz : z<outerLength p q) :
    step (p*q) (outerEmbed p q z)=outerEmbed p q ((z+1)%outerLength p q) := by
  have hprefix : orbit (p*q) z=outerEmbed p q z := orbit_prefix hp hq hqp z hz
  calc
    _ = step (p*q) (orbit (p*q) z) := by rw [hprefix]
    _ = orbit (p*q) (z+1) := rfl
    _ = _ := orbit_closed_form hp hq hqp (z+1)

theorem iterateFrom_outer_coordinate {p q z : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q<p) (hz : z<outerLength p q) (t : ℕ) :
    iterateFrom (p*q) (outerEmbed p q z) t=outerEmbed p q ((z+t)%outerLength p q) := by
  induction t with
  | zero => simp [iterateFrom,Nat.mod_eq_of_lt hz]
  | succ t ih =>
    rw [iterateFrom,ih,step_outer_coordinate hp hq hqp
      (Nat.mod_lt _ (outerLength_pos hp hq hqp))]
    simp [Nat.mod_add_mod,Nat.add_assoc]

theorem state_coordinate_cases {p q x : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q<p) (hx : x<p*q) :
    (x<q ∧ x<outerLength p q ∧ outerEmbed p q x=x) ∨
    (q≤x ∧ x<p ∧ x-q<p-q ∧ q+(x-q)=x) ∨
    (p≤x ∧ x-(p-q)<outerLength p q ∧ outerEmbed p q (x-(p-q))=x) := by
  have hqL := outerLength_gt_q hp hq hqp
  have hgapN : p-q≤p*q := le_trans (Nat.sub_le p q) (Nat.le_mul_of_pos_right p hq.pos)
  by_cases hxq : x<q
  · exact Or.inl ⟨hxq,lt_trans hxq hqL,by simp [outerEmbed,hxq]⟩
  · by_cases hxp : x<p
    · exact Or.inr (Or.inl ⟨by omega,hxp,by omega,by omega⟩)
    · right
      right
      refine ⟨by omega,?_,?_⟩
      · unfold outerLength
        omega
      · have hout : ¬x-(p-q)<q := by omega
        simp only [outerEmbed,hout,ite_false]
        omega

theorem iterateFrom_closed_form {p q x : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q<p) (hx : x<p*q) (t : ℕ) :
    iterateFrom (p*q) x t=
      if x<q then outerEmbed p q ((x+t)%outerLength p q)
      else if x<p then q+((x-q+t)%(p-q))
      else outerEmbed p q ((x-(p-q)+t)%outerLength p q) := by
  rcases state_coordinate_cases hp hq hqp hx with hleft | hinner | hright
  · rw [ite_eq_left hleft.1]
    simpa only [hleft.2.2] using iterateFrom_outer_coordinate hp hq hqp hleft.2.1 t
  · rw [ite_eq_right (by omega),ite_eq_left hinner.2.1]
    simpa only [hinner.2.2.2] using iterateFrom_inner_coordinate hp hq hqp hinner.2.2.1 t
  · rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    simpa only [hright.2.2] using iterateFrom_outer_coordinate hp hq hqp hright.2.1 t

theorem inner_return_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p) (t : ℕ) :
    iterateFrom (p*q) q t=q ↔ p-q∣t := by
  have hd : 0<p-q := by omega
  have h := iterateFrom_inner_coordinate hp hq hqp (z := 0) hd t
  simp only [Nat.add_zero,Nat.zero_add] at h
  rw [h]
  simp [Nat.dvd_iff_mod_eq_zero]

theorem all_states_return_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p) (t : ℕ) :
    (∀ x, x<p*q → iterateFrom (p*q) x t=x) ↔ outerLength p q∣t ∧ p-q∣t := by
  constructor
  · intro hall
    constructor
    · apply (orbit_eq_zero_iff hp hq hqp t).mp
      rw [← iterateFrom_zero]
      exact hall 0 (Nat.mul_pos hp.pos hq.pos)
    · apply (inner_return_iff hp hq hqp t).mp
      apply hall q
      simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hq.pos
  · rintro ⟨houter,hinner⟩ x hx
    have ho := Nat.mod_eq_zero_of_dvd houter
    have hi := Nat.mod_eq_zero_of_dvd hinner
    rcases state_coordinate_cases hp hq hqp hx with hleft | hmid | hright
    · have h := iterateFrom_outer_coordinate hp hq hqp hleft.2.1 t
      simpa [Nat.add_mod,ho,Nat.mod_eq_of_lt hleft.2.1,hleft.2.2] using h
    · have h := iterateFrom_inner_coordinate hp hq hqp hmid.2.2.1 t
      simpa [Nat.add_mod,hi,Nat.mod_eq_of_lt hmid.2.2.1,hmid.2.2.2] using h
    · have h := iterateFrom_outer_coordinate hp hq hqp hright.2.1 t
      simpa [Nat.add_mod,ho,Nat.mod_eq_of_lt hright.2.1,hright.2.2] using h

theorem all_states_return_iff_lcm {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p) (t : ℕ) :
    (∀ x, x<p*q → iterateFrom (p*q) x t=x) ↔ Nat.lcm (outerLength p q) (p-q)∣t := by
  rw [all_states_return_iff hp hq hqp t,Nat.lcm_dvd_iff]

theorem outerEmbed_injective (p q : ℕ) : Function.Injective (outerEmbed p q) := by
  intro a b hab
  unfold outerEmbed at hab
  split_ifs at hab <;> omega

theorem orbit_eq_iff_mod_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q<p) (t u : ℕ) :
    orbit (p*q) t=orbit (p*q) u ↔ t%outerLength p q=u%outerLength p q := by
  rw [orbit_closed_form hp hq hqp t,orbit_closed_form hp hq hqp u]
  exact (outerEmbed_injective p q).eq_iff

end PnScaling
