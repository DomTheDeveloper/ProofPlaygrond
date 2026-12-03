module
public import PnCycles
public import Mathlib.Logic.Function.Iterate
@[expose] public section

/-! Inverse PN dynamics, exact endpoints, and factor extraction.
Author: Dom the Developer. Existing forward definitions and cycle proofs are reused. -/
namespace PNRecovery.Endpoint

abbrev divisorSwap := PnScaling.divisorSwap
abbrev pn := PnScaling.step
abbrev outerLength := PnScaling.outerLength
abbrev outerState := PnScaling.outerEmbed

def pnBackward (N x : ℕ) : ℕ := (divisorSwap N x+N-1)%N
def endpoint (N : ℕ) : ℕ := (pn N)^[Nat.sqrt N] 0

theorem iterate_eq_iterateFrom (N x k : ℕ) :
    (pn N)^[k] x=PnScaling.iterateFrom N x k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih]; rfl

theorem iterate_zero_eq_orbit (N k : ℕ) : (pn N)^[k] 0=PnScaling.orbit N k := by
  rw [iterate_eq_iterateFrom,PnScaling.iterateFrom_zero]

theorem divisorSwap_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (_hqp : q<p) (x : ℕ) :
    divisorSwap (p*q) x=if x=q then p else if x=p then q else x := by
  by_cases hxq : x=q
  · subst x
    simpa using PnScaling.divisorSwap_at_q hp hq
  · by_cases hxp : x=p
    · subst x
      simpa [hxq] using PnScaling.divisorSwap_at_p hp hq
    · simpa [hxq,hxp] using PnScaling.divisorSwap_fixed hp hq hxp hxq

theorem divisorSwap_involutive {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q<p) : Function.Involutive (divisorSwap (p*q)) := by
  intro x
  simp only [divisorSwap_semiprime hp hq hqp]
  split_ifs <;> omega

theorem divisorSwap_lt {p q x : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q<p) (hx : x<p*q) : divisorSwap (p*q) x<p*q := by
  rw [divisorSwap_semiprime hp hq hqp]
  have hpN : p<p*q := by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos
  have hqN : q<p*q := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hq.pos
  split_ifs <;> assumption

theorem pn_lt {p q x : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p) : pn (p*q) x<p*q := by
  exact divisorSwap_lt hp hq hqp (Nat.mod_lt _ (Nat.mul_pos hp.pos hq.pos))

private theorem predecessor_successor {N x : ℕ} (hN : 0<N) (hx : x<N) :
    (((x+1)%N)+N-1)%N=x := by
  by_cases he : x+1=N
  · rw [he,Nat.mod_self]
    have hpred : N-1=x := by omega
    simp [hpred,Nat.mod_eq_of_lt hx]
  · rw [Nat.mod_eq_of_lt (show x+1<N by omega)]
    have hsum : x+1+N-1=x+N := by omega
    rw [hsum,Nat.add_mod_right,Nat.mod_eq_of_lt hx]

private theorem successor_predecessor {N x : ℕ} (hN : 0<N) (hx : x<N) :
    (((x+N-1)%N)+1)%N=x := by
  by_cases he : x=0
  · subst x
    have hpred : N-1<N := by omega
    simp only [Nat.zero_add,Nat.mod_eq_of_lt hpred]
    have hsum : N-1+1=N := by omega
    rw [hsum,Nat.mod_self]
  · have hsum : x+N-1=(x-1)+N := by omega
    rw [hsum,Nat.add_mod_right,Nat.mod_eq_of_lt (show x-1<N by omega)]
    have hsucc : x-1+1=x := by omega
    rw [hsucc,Nat.mod_eq_of_lt hx]

theorem backward_forward {p q x : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q<p) (hx : x<p*q) : pnBackward (p*q) (pn (p*q) x)=x := by
  unfold pnBackward pn PnScaling.step
  rw [divisorSwap_involutive hp hq hqp]
  exact predecessor_successor (Nat.mul_pos hp.pos hq.pos) hx

theorem forward_backward {p q x : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q<p) (hx : x<p*q) : pn (p*q) (pnBackward (p*q) x)=x := by
  unfold pn pnBackward PnScaling.step
  rw [successor_predecessor (Nat.mul_pos hp.pos hq.pos) (divisorSwap_lt hp hq hqp hx)]
  exact divisorSwap_involutive hp hq hqp x

theorem orbit_forward {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p) (k : ℕ) :
    (pn (p*q))^[k] 0=outerState p q (k%outerLength p q) := by
  rw [iterate_zero_eq_orbit]
  exact PnScaling.orbit_closed_form hp hq hqp k

theorem orbit_closes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p) :
    (pn (p*q))^[outerLength p q] 0=0 := by
  rw [iterate_zero_eq_orbit]
  exact PnScaling.orbit_outer_return hp hq hqp

theorem orbit_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p) (k : ℕ) :
    (pn (p*q))^[k] 0<p*q := by
  cases k with
  | zero => simpa using Nat.mul_pos hp.pos hq.pos
  | succ k => rw [Function.iterate_succ_apply']; exact pn_lt hp hq hqp

theorem backward_one_lap {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q<p) (k : ℕ) (hk : k≤outerLength p q) :
    (pnBackward (p*q))^[k] 0=(pn (p*q))^[outerLength p q-k] 0 := by
  induction k with
  | zero => simp [orbit_closes hp hq hqp]
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih (by omega)]
    have he : outerLength p q-k=(outerLength p q-(k+1))+1 := by omega
    rw [he,Function.iterate_succ_apply']
    exact backward_forward hp hq hqp (orbit_lt hp hq hqp _)

theorem backward_closes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p) :
    (pnBackward (p*q))^[outerLength p q] 0=0 := by
  simpa using backward_one_lap hp hq hqp (outerLength p q) (by omega)

theorem backward_multiple_length {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q<p) (m : ℕ) : (pnBackward (p*q))^[outerLength p q*m] 0=0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,Function.iterate_add_apply,backward_closes hp hq hqp,ih]

theorem orbit_backward {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p) (k : ℕ) :
    (pnBackward (p*q))^[k] 0=
      outerState p q ((outerLength p q-(k%outerLength p q))%outerLength p q) := by
  have hL : 0<outerLength p q := PnScaling.outerLength_pos hp hq hqp
  have hm : k%outerLength p q<outerLength p q := Nat.mod_lt _ hL
  conv_lhs => rw [← Nat.mod_add_div k (outerLength p q)]
  rw [Function.iterate_add_apply,backward_multiple_length hp hq hqp,
    backward_one_lap hp hq hqp _ (by omega),orbit_forward hp hq hqp]

def pnEquiv {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p) :
    Equiv (Fin (p*q)) (Fin (p*q)) where
  toFun x := ⟨pn (p*q) x,pn_lt hp hq hqp⟩
  invFun x := ⟨pnBackward (p*q) x,Nat.mod_lt _ (Nat.mul_pos hp.pos hq.pos)⟩
  left_inv x := Fin.ext (backward_forward hp hq hqp x.isLt)
  right_inv x := Fin.ext (forward_backward hp hq hqp x.isLt)

theorem endpoint_eq_sqrt_add_gap {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p) :
    endpoint (p*q)=Nat.sqrt (p*q)+(p-q) := by
  unfold endpoint
  rw [iterate_zero_eq_orbit]
  exact PnScaling.sqrt_endpoint hp hq hqp

theorem endpoint_recovers_gap {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p) :
    endpoint (p*q)-Nat.sqrt (p*q)=p-q := by
  rw [endpoint_eq_sqrt_add_gap hp hq hqp]
  omega

theorem gap_discriminant {p q : ℕ} (hqp : q≤p) : (p-q)^2+4*(p*q)=(p+q)^2 := by
  have := Nat.sub_add_cancel hqp
  grind

theorem recover_factors_from_gap {p q : ℕ} (hqp : q≤p) :
    (Nat.sqrt ((p-q)^2+4*(p*q))+(p-q))/2=p ∧
    (Nat.sqrt ((p-q)^2+4*(p*q))-(p-q))/2=q := by
  rw [gap_discriminant hqp,Nat.sqrt_eq']
  omega

theorem recover_factors_from_endpoint {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p) :
    let d := endpoint (p*q)-Nat.sqrt (p*q)
    (Nat.sqrt (d^2+4*(p*q))+d)/2=p ∧ (Nat.sqrt (d^2+4*(p*q))-d)/2=q := by
  dsimp
  rw [endpoint_recovers_gap hp hq hqp]
  exact recover_factors_from_gap (by omega)

theorem half_gap_factorization (N y t : ℤ) (h : y^2-t^2=N) : (y+t)*(y-t)=N := by grind

theorem half_gap_proper_factors (N y t : ℤ) (h : y^2-t^2=N) (ht : 0≤t) (hq : 1<y-t) :
    1<y-t ∧ y-t≤y+t ∧ (y+t)*(y-t)=N :=
  ⟨hq,by omega,half_gap_factorization N y t h⟩

theorem proper_divisor_bounds {N x : ℕ} (hN : 2≤N)
    (hx1 : 1<x) (hxN : x<N) (hd : x∣N) : N.minFac≤x ∧ x≤N/N.minFac := by
  have hr : 0<N.minFac := (Nat.minFac_prime (by omega : N≠1)).pos
  have he : x*(N/x)=N := Nat.mul_div_cancel' hd
  have hc : 2≤N/x := by
    by_contra hn
    have hm := Nat.mul_le_mul_left x (show N/x≤1 by omega)
    omega
  have hrc : N.minFac≤N/x := Nat.minFac_le_of_dvd hc (Nat.div_dvd_of_dvd hd)
  refine ⟨Nat.minFac_le_of_dvd (by omega) hd,?_⟩
  apply (Nat.le_div_iff_mul_le hr).mpr
  exact (Nat.mul_le_mul_left x hrc).trans_eq he

theorem divisorSwap_outside_factor_range {N x : ℕ} (hN : 2≤N)
    (hx : x<N.minFac ∨ N/N.minFac<x) : PnScaling.divisorSwap N x=x := by
  unfold PnScaling.divisorSwap
  split_ifs with h
  · have hb := proper_divisor_bounds hN h.1 h.2.1 h.2.2
    omega
  · rfl

/-- The prefix through sqrt(N), for every integer N at least two. -/
theorem least_factor_prefix {N : ℕ} (hN : 2≤N) (k : ℕ) (hk : k≤Nat.sqrt N) :
    (pn N)^[k] 0=if k<N.minFac then k else k+(N/N.minFac-N.minFac) := by
  have hrp := Nat.minFac_prime (by omega : N≠1)
  have hr2 := hrp.two_le
  have hprod : N.minFac*(N/N.minFac)=N := Nat.mul_div_cancel' (Nat.minFac_dvd N)
  have hsN : Nat.sqrt N<N := Nat.sqrt_lt_self (by omega)
  induction k with
  | zero => simp [hrp.pos]
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih (by omega)]
    unfold pn PnScaling.step
    by_cases hkr : k<N.minFac
    · rw [ite_eq_left hkr]
      rw [Nat.mod_eq_of_lt (show k+1<N by omega)]
      by_cases hnext : k+1<N.minFac
      · rw [ite_eq_left hnext,divisorSwap_outside_factor_range hN (Or.inl hnext)]
      · have he : k+1=N.minFac := by omega
        have hrN : N.minFac<N := by omega
        have hrM : N.minFac≤N/N.minFac := by
          apply (Nat.le_div_iff_mul_le hrp.pos).mpr
          exact (Nat.mul_le_mul (show N.minFac≤Nat.sqrt N by omega)
            (show N.minFac≤Nat.sqrt N by omega)).trans (Nat.sqrt_le N)
        rw [ite_eq_right hnext,he]
        simp only [PnScaling.divisorSwap,hrp.one_lt,hrN,
          Nat.minFac_dvd,and_self,ite_true]
        omega
    · rw [ite_eq_right hkr]
      have hsr : N.minFac≤Nat.sqrt N := by omega
      have hsM : Nat.sqrt N≤N/N.minFac := by
        apply (Nat.le_div_iff_mul_le hrp.pos).mpr
        exact (Nat.mul_le_mul_left (Nat.sqrt N) hsr).trans (Nat.sqrt_le N)
      have hrM : N.minFac≤N/N.minFac := hsr.trans hsM
      have htwice : 2*(N/N.minFac)≤N := by
        simpa [hprod] using Nat.mul_le_mul_right (N/N.minFac) hr2
      have hnext : k+(N/N.minFac-N.minFac)+1<N := by omega
      have habove : N/N.minFac<k+(N/N.minFac-N.minFac)+1 := by omega
      rw [Nat.mod_eq_of_lt hnext,divisorSwap_outside_factor_range hN (Or.inr habove),
        ite_eq_right (show ¬k+1<N.minFac by omega)]
      omega

/-- Natural subtraction implements max(0,N/minFac(N)-minFac(N)). -/
theorem endpoint_eq_least_factor_formula {N : ℕ} (hN : 2≤N) :
    endpoint N=Nat.sqrt N+(N/N.minFac-N.minFac) := by
  unfold endpoint
  rw [least_factor_prefix hN _ (by omega)]
  by_cases hprime : N.Prime
  · have hsN : Nat.sqrt N<N := Nat.sqrt_lt_self (by omega)
    simp [hprime.minFac_eq,hsN,Nat.div_self (by omega : 0<N),
      Nat.sub_eq_zero_of_le (show 1≤N by omega)]
  · have hrs : N.minFac≤Nat.sqrt N :=
      Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hprime)
    exact ite_eq_right (by omega)

def recoverPair (N E : ℕ) : ℕ × ℕ :=
  let d := E-Nat.sqrt N
  let r := Nat.sqrt (d^2+4*N)
  ((r+d)/2,(r-d)/2)

theorem recoverPair_endpoint_composite {N : ℕ} (hN : 2≤N) (hnp : ¬N.Prime) :
    recoverPair N (endpoint N)=(N/N.minFac,N.minFac) := by
  have hrM : N.minFac≤N/N.minFac := Nat.minFac_le_div (by omega) hnp
  have hprod : (N/N.minFac)*N.minFac=N := by
    simpa [Nat.mul_comm] using Nat.mul_div_cancel' (Nat.minFac_dvd N)
  have h := recover_factors_from_gap hrM
  simp only [hprod] at h
  unfold recoverPair
  rw [endpoint_eq_least_factor_formula hN]
  simp only [Nat.add_sub_cancel_left]
  exact Prod.ext h.1 h.2

theorem recoverPair_endpoint_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p) :
    recoverPair (p*q) (endpoint (p*q))=(p,q) := by
  unfold recoverPair
  exact Prod.ext (recover_factors_from_endpoint hp hq hqp).1
    (recover_factors_from_endpoint hp hq hqp).2

end PNRecovery.Endpoint
