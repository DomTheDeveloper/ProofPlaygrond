import FermatWindow
import Mathlib.Data.Nat.GCD.Basic

/-! Exact integer windows and factor recovery from a public list of rational slopes. -/
namespace Antiprime.WeightedFermat

open Antiprime.FermatWindow (ceilSqrt ceil_le le_ceil_square)

/-- Absolute difference on natural numbers. -/
def gap (u v : ℕ) : ℕ := (u-v) + (v-u)

theorem sum_gap (u v : ℕ) :
    (u+v)^2 = 4*(u*v)+(gap u v)^2 ∧ (u+v+gap u v)/2 = max u v := by
  rcases le_total u v with h | h
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    have hg : gap u (u+t) = t := by unfold gap; omega
    rw [hg, max_eq_right (by omega : u ≤ u+t)]
    exact ⟨by ring, by omega⟩
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    have hg : gap (v+t) v = t := by unfold gap; omega
    rw [hg, max_eq_left (by omega : v ≤ v+t)]
    exact ⟨by ring, by omega⟩

theorem weighted_identity (a b p q : ℕ) :
    (a*p+b*q)^2 = 4*a*b*(p*q) + (gap (a*p) (b*q))^2 := by
  rw [(sum_gap (a*p) (b*q)).1]
  ring

/-- The smallest possible integer window for the true weighted sum.
The second condition gives an exact integer test for any proposed window size. -/
theorem exact_window (a b p q B : ℕ) :
    let t := 4*a*b*(p*q)
    let r := ceilSqrt t
    let x := a*p+b*q
    let d := gap (a*p) (b*q)
    r ≤ x ∧ (x-r ≤ B ↔ d^2 ≤ (r+B)^2-t) ∧
      (x-r)*(x+r) + (r^2-t) = d^2 := by
  let t := 4*a*b*(p*q)
  let r := ceilSqrt t
  let x := a*p+b*q
  let d := gap (a*p) (b*q)
  change r ≤ x ∧ (x-r ≤ B ↔ d^2 ≤ (r+B)^2-t) ∧ (x-r)*(x+r)+(r^2-t)=d^2
  have ident : x^2 = t+d^2 := weighted_identity ..
  have hrx : r ≤ x := ceil_le (by omega : t ≤ x^2)
  have htr : t ≤ r^2 := le_ceil_square t
  have htB : t ≤ (r+B)^2 := htr.trans (Nat.pow_le_pow_left (by omega : r ≤ r+B) 2)
  have sqrel : x ≤ r+B ↔ x^2 ≤ (r+B)^2 := by
    constructor
    · intro h
      exact Nat.pow_le_pow_left h 2
    · intro h
      by_contra! hc
      nlinarith [Nat.pow_le_pow_left (show r+B+1 ≤ x by omega) 2]
  refine ⟨hrx, ?_, ?_⟩
  · omega
  · obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le hrx
    have sub : x-r=e := by omega
    rw [sub,he]
    rw [he] at ident
    have rr := Nat.sub_add_cancel htr
    nlinarith

/-- A checkpoint uses only the product, the slope, and its candidate sum. -/
def step (n a b x : ℕ) : Option ℕ :=
  let t := 4*a*b*n
  let y := (x^2-t).sqrt
  let g := ((x+y)/2).gcd n
  if t ≤ x^2 ∧ y^2=x^2-t ∧ 1<g ∧ g<n then some g else none

theorem step_sound {n a b x g : ℕ} (h : step n a b x = some g) :
    1 < g ∧ g < n ∧ g ∣ n := by
  unfold step at h
  dsimp only at h
  split at h
  next hc =>
    cases h
    exact ⟨hc.2.2.1, hc.2.2.2, Nat.gcd_dvd_right ..⟩
  next => contradiction

/-- At the true weighted sum, taking the larger of the two weighted factors
and a single gcd returns p or q, irrespective of their order or parity. -/
theorem step_recovers {a b p q : ℕ} (hp : 1<p) (hq : 1<q)
    (ha : a.Coprime (p*q)) (hb : b.Coprime (p*q)) :
    step (p*q) a b (a*p+b*q) =
      some (if a*p ≤ b*q then q else p) := by
  let x := a*p+b*q
  let t := 4*a*b*(p*q)
  let d := gap (a*p) (b*q)
  have h : x^2=t+d^2 := weighted_identity ..
  have ht : t ≤ x^2 := by omega
  have hd : x^2-t=d^2 := by omega
  have hsum : (x+d)/2 = max (a*p) (b*q) := (sum_gap ..).2
  have hpN : p<p*q := by simpa using Nat.mul_lt_mul_of_pos_left hq (by omega : 0<p)
  have hqN : q<p*q := by simpa using Nat.mul_lt_mul_of_pos_right hp (by omega : 0<q)
  change step (p*q) a b x = _
  unfold step
  change (if t ≤ x^2 ∧ (x^2-t).sqrt^2=x^2-t ∧ 1<((x+(x^2-t).sqrt)/2).gcd (p*q) ∧
      ((x+(x^2-t).sqrt)/2).gcd (p*q)<p*q then some (((x+(x^2-t).sqrt)/2).gcd (p*q)) else none) = _
  rw [hd,Nat.sqrt_eq',hsum]
  by_cases leab : a*p ≤ b*q
  · have gcdq := Nat.gcd_mul_of_coprime_of_dvd hb (dvd_mul_left q p)
    simp [gcdq, ht, hq, hqN, leab]
  · have gcdp := Nat.gcd_mul_of_coprime_of_dvd ha (dvd_mul_right p q)
    simp [max_eq_left (by omega : b*q ≤ a*p), gcdp, ht, hp, hpN, leab]

/-- Search all offsets 0 through B at each of the supplied slopes. -/
def scan (n B : ℕ) (slopes : List (ℕ × ℕ)) : Option ℕ :=
  slopes.findSome? fun (a,b) =>
    (List.range (B+1)).findSome? fun j => step n a b (ceilSqrt (4*a*b*n) + j)

theorem scan_sound {n B g : ℕ} {slopes : List (ℕ × ℕ)} (hit : scan n B slopes = some g) :
    1<g ∧ g<n ∧ g ∣ n := by
  obtain ⟨⟨a,b⟩,_,hs⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨j,_,hj⟩ := List.exists_of_findSome?_eq_some hs
  exact step_sound hj

/-- The first successful checkpoint gives a verified nontrivial divisor as
soon as at least one slope's exact window condition holds. -/
theorem scan_complete {a b p q B : ℕ} {slopes : List (ℕ × ℕ)}
    (hp : 1<p) (hq : 1<q) (ha : a.Coprime (p*q)) (hb : b.Coprime (p*q))
    (hm : (a,b) ∈ slopes)
    (bound : (gap (a*p) (b*q))^2 ≤ (ceilSqrt (4*a*b*(p*q))+B)^2 - 4*a*b*(p*q)) :
    (scan (p*q) B slopes).isSome := by
  obtain ⟨lo,iff,_⟩ := exact_window a b p q B
  let x := a*p+b*q
  let r := ceilSqrt (4*a*b*(p*q))
  have dist : x-r ≤ B := iff.mpr bound
  have hxr : r ≤ x := lo
  unfold scan
  apply List.findSome?_isSome_iff.mpr
  refine ⟨(a,b), hm, ?_⟩
  apply List.findSome?_isSome_iff.mpr
  refine ⟨x-r, List.mem_range.mpr (by omega), ?_⟩
  change (step (p*q) a b (r+(x-r))).isSome
  rw [show r+(x-r)=x by omega, step_recovers hp hq ha hb]
  rfl

end Antiprime.WeightedFermat
