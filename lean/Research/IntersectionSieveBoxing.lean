import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-!
# Intersection sieve boxing

Dom the Developer

A finite Boolean sieve keeps a shared ordered witness. Two independent weighted
coordinates admit an exact integer pullback to the multiplication hyperbola.
The gcd lemmas apply after a congruence of squares has been obtained, regardless
of which factoring method produced it.
-/

namespace Research.IntersectionSieveBoxing

abbrev Point := ℕ × ℕ

/-- The smaller prime is the first coordinate. -/
def IsVertex (N : ℕ) (v : Point) : Prop :=
  v.1.Prime ∧ v.2.Prime ∧ v.1 < v.2 ∧ v.1 * v.2 = N

abbrev Test := Point → Bool

def SoundOn (N : ℕ) (tests : List Test) : Prop :=
  ∀ t ∈ tests, ∀ v, IsVertex N v → t v = true

/-- The box argument may be any finite candidate list, in any order. -/
def survivors (box : List Point) (tests : List Test) : List Point :=
  box.filter (fun v => tests.all (fun test => test v))

theorem mem_survivors {box : List Point} {tests : List Test} {v : Point} :
    v ∈ survivors box tests ↔ v ∈ box ∧ ∀ t ∈ tests, t v = true := by
  simp only [survivors, List.mem_filter, List.all_eq_true]

theorem append_iff {box : List Point} {left right : List Test} {v : Point} :
    v ∈ survivors box (left ++ right) ↔
      v ∈ survivors box left ∧ v ∈ survivors box right := by
  simp only [mem_survivors, List.mem_append]
  constructor
  · rintro ⟨hv, ht⟩
    exact ⟨⟨hv, fun t h => ht t (Or.inl h)⟩, ⟨hv, fun t h => ht t (Or.inr h)⟩⟩
  · rintro ⟨⟨hv, hl⟩, ⟨_, hr⟩⟩
    exact ⟨hv, fun t h => h.elim (hl t) (hr t)⟩

theorem shared_witness {box : List Point} {left right : List Test} :
    (∃ v, v ∈ survivors box (left ++ right)) ↔
      ∃ v, v ∈ survivors box left ∧ v ∈ survivors box right := by
  simp only [append_iff]

theorem preserves_vertex {N : ℕ} {box : List Point} {tests : List Test}
    (sound : SoundOn N tests) {v : Point} (hb : v ∈ box) (hv : IsVertex N v) :
    v ∈ survivors box tests :=
  mem_survivors.mpr ⟨hb, fun t ht => sound t ht v hv⟩

theorem prune_empty {N : ℕ} {box : List Point} {tests : List Test}
    (sound : SoundOn N tests) (empty : survivors box tests = []) :
    ¬ ∃ v ∈ box, IsVertex N v := by
  rintro ⟨v, hb, hv⟩
  have hm := preserves_vertex sound hb hv
  simp [empty] at hm

/-- Test bounds for a weighted coordinate or filter its residue with any Boolean predicate. -/
def strip (a b : ℤ) (accept : ℤ → Bool) (v : Point) : Bool :=
  accept (a * (v.1 : ℤ) + b * (v.2 : ℤ))

theorem strip_sound {N : ℕ} {a b : ℤ} {accept : ℤ → Bool}
    (necessary : ∀ q p : ℕ, q.Prime → p.Prime → q < p → q*p = N →
      accept (a * (q : ℤ) + b * (p : ℤ)) = true) :
    SoundOn N [strip a b accept] := by
  intro t ht v hv
  obtain rfl : t = strip a b accept := by simpa using ht
  exact necessary v.1 v.2 hv.1 hv.2.1 hv.2.2.1 hv.2.2.2

/-- Parameterize a primitive row using a Bézout pair U,V. Its two integer
coordinates share one k. The second strip moves in strides of the determinant. -/
theorem primitive_row_parameter (a b c d U V s x y : ℤ) (bez : a*U+b*V=1)
    (row : a*x+b*y=s) :
    ∃ k : ℤ, k=V*x-U*y ∧ x=U*s+b*k ∧ y=V*s-a*k ∧
      c*x+d*y=(c*U+d*V)*s-(a*d-b*c)*k := by
  let k := V*x-U*y
  have hx : U*s+b*k=x := by
    calc
      U*s+b*k = (a*U+b*V)*x := by rw [← row]; dsimp [k]; ring
      _ = x := by rw [bez, one_mul]
  have hy : V*s-a*k=y := by
    calc
      V*s-a*k = (a*U+b*V)*y := by rw [← row]; dsimp [k]; ring
      _ = y := by rw [bez, one_mul]
  refine ⟨k, rfl, hx.symm, hy.symm, ?_⟩
  calc
    c*x+d*y = c*(U*s+b*k)+d*(V*s-a*k) := by rw [hx, hy]
    _ = _ := by ring

/-- Exact shared-witness test on two strip coordinates. Divisibility recovers
integer coordinates; the last polynomial equation forces their product. Signs,
order, primality, and additional box bounds may be checked on the decoded pair. -/
theorem two_strip_pullback (a b c d N s t : ℤ) (hd : a*d-b*c ≠ 0) :
    (∃ x y : ℤ, a*x+b*y = s ∧ c*x+d*y = t ∧ x*y=N) ↔
      (a*d-b*c) ∣ (d*s-b*t) ∧
      (a*d-b*c) ∣ (a*t-c*s) ∧
      (d*s-b*t)*(a*t-c*s) = (a*d-b*c)^2*N := by
  constructor
  · rintro ⟨x, y, rfl, rfl, rfl⟩
    exact ⟨⟨x, by ring⟩, ⟨y, by ring⟩, by ring⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, hprod⟩
    refine ⟨x, y, mul_left_cancel₀ hd ?_, mul_left_cancel₀ hd ?_,
      mul_left_cancel₀ (pow_ne_zero 2 hd) ?_⟩
    · calc
        (a*d-b*c)*(a*x+b*y) = a*((a*d-b*c)*x)+b*((a*d-b*c)*y) := by ring
        _ = a*(d*s-b*t)+b*(a*t-c*s) := by rw [← hx, ← hy]
        _ = (a*d-b*c)*s := by ring
    · calc
        (a*d-b*c)*(c*x+d*y) = c*((a*d-b*c)*x)+d*((a*d-b*c)*y) := by ring
        _ = c*(d*s-b*t)+d*(a*t-c*s) := by rw [← hx, ← hy]
        _ = (a*d-b*c)*t := by ring
    · calc
        (a*d-b*c)^2*(x*y) = ((a*d-b*c)*x)*((a*d-b*c)*y) := by ring
        _ = (d*s-b*t)*(a*t-c*s) := by rw [← hx, ← hy]
        _ = (a*d-b*c)^2*N := hprod

/-- Exact modular pullback. Scaling the product modulus by the square of the
determinant preserves its information even when the modulus shares a prime
factor with the determinant. The divisibility formulation includes modulus zero. -/
theorem two_strip_modular_pullback (a b c d N M s t : ℤ) (hd : a*d-b*c ≠ 0) :
    (∃ x y : ℤ, a*x+b*y = s ∧ c*x+d*y = t ∧ M ∣ x*y-N) ↔
      (a*d-b*c) ∣ (d*s-b*t) ∧
      (a*d-b*c) ∣ (a*t-c*s) ∧
      ((a*d-b*c)^2*M) ∣ (d*s-b*t)*(a*t-c*s) - (a*d-b*c)^2*N := by
  constructor
  · rintro ⟨x, y, hs, ht, k, hk⟩
    obtain ⟨hu, hv, huv⟩ := (two_strip_pullback a b c d (x*y) s t hd).mp
      ⟨x, y, hs, ht, rfl⟩
    refine ⟨hu, hv, k, ?_⟩
    calc
      (d*s-b*t)*(a*t-c*s) - (a*d-b*c)^2*N = (a*d-b*c)^2*(x*y-N) := by
        rw [huv]; ring
      _ = ((a*d-b*c)^2*M)*k := by rw [hk]; ring
  · rintro ⟨hu, hv, k, hk⟩
    have hprod : (d*s-b*t)*(a*t-c*s) = (a*d-b*c)^2*(N+M*k) := by
      rw [sub_eq_iff_eq_add.mp hk]; ring
    obtain ⟨x, y, hs, ht, he⟩ := (two_strip_pullback a b c d (N+M*k) s t hd).mpr
      ⟨hu, hv, hprod⟩
    exact ⟨x, y, hs, ht, k, by rw [he]; ring⟩

/-- A mixed sign at two prime factors forces an exact gcd split. The argument
uses one of the two unsigned sign magnitudes, such as |X-Y| or X+Y. -/
theorem mixed_sign_gcd {q p z : ℕ} (hp : p.Prime) (hq : q ∣ z) (hn : ¬p ∣ z) :
    Nat.gcd (q*p) z = q := by
  rw [Nat.Coprime.gcd_mul_right_cancel q (hp.coprime_iff_not_dvd.mpr hn),
    Nat.gcd_eq_left hq]

/-- Each prime has at least one sign when the semiprime divides the product
of the two sign magnitudes. These choices may coincide at both primes. -/
theorem square_sign_alternatives {q p minus plus : ℕ} (hq : q.Prime) (hp : p.Prime)
    (h : q*p ∣ minus*plus) :
    (q ∣ minus ∨ q ∣ plus) ∧ (p ∣ minus ∨ p ∣ plus) := by
  exact ⟨hq.dvd_mul.mp ((dvd_mul_right q p).trans h),
    hp.dvd_mul.mp ((dvd_mul_left p q).trans h)⟩

/-- A nontrivial square dependency splits a product of distinct primes.
The sign magnitudes are public integer computations. Reorder X,Y so X ≥ Y. -/
theorem nontrivial_square_split {q p X Y : ℕ}
    (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (congr : Nat.ModEq (q*p) (Y*Y) (X*X))
    (minus : ¬ q*p ∣ X-Y) (plus : ¬ q*p ∣ X+Y) :
    Nat.gcd (q*p) (X-Y) = q ∨ Nat.gcd (q*p) (X-Y) = p := by
  have signProduct : q*p ∣ (X-Y)*(X+Y) := by
    simpa only [Nat.mul_self_sub_mul_self_eq, Nat.mul_comm (X+Y) (X-Y)] using congr.dvd'
  obtain ⟨qsign, psign⟩ := square_sign_alternatives hq hp signProduct
  have cop := (Nat.coprime_primes hq hp).mpr hne
  by_cases qm : q ∣ X-Y
  · exact Or.inl (mixed_sign_gcd hp qm (fun pm => minus (cop.mul_dvd_of_dvd_of_dvd qm pm)))
  · have qp := qsign.resolve_left qm
    have pm := psign.resolve_right (fun pp => plus (cop.mul_dvd_of_dvd_of_dvd qp pp))
    exact Or.inr (by rw [Nat.mul_comm q p]; exact mixed_sign_gcd hq pm qm)

/-- Different existential witnesses can pass individual filters. -/
theorem separate_checks_can_disagree :
    let box : List Point := [(3,5), (7,11)]
    let left : Test := fun v => v.1 == 3
    let right : Test := fun v => v.2 == 11
    survivors box [left] ≠ [] ∧ survivors box [right] ≠ [] ∧
      survivors box [left,right] = [] := by decide

end Research.IntersectionSieveBoxing
