import Separator
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Public residue menus

Dom the Developer

A collision of two public values at precisely one prime gives a separating
residue. A second construction emits two candidates when a public weighted
discriminant is a square. Each finite menu is computed without the factors.
The proofs state explicit sufficient coverage hypotheses for the menus.
-/

namespace ResidueMenus

open GeneralSieve

/-- An unsigned difference that also works when the two labels are unsorted. -/
def delta (x y : Nat) := max x y - min x y

theorem dvd_delta_iff (r x y : Nat) : r ∣ delta x y ↔ x ≡ y [MOD r] := by
  rcases le_total x y with h | h
  · simpa only [delta, max_eq_right h, min_eq_left h] using
      (Nat.modEq_iff_dvd' h).symm
  · rw [delta, max_eq_left h, min_eq_right h, ← Nat.modEq_iff_dvd' h]
    exact ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩

/-- Every pair in the menu depends only on values chosen by the generator. -/
def collisionStream (pairs : List (Nat × Nat)) : List Nat :=
  pairs.map fun xy => delta xy.1 xy.2

/-- Exact condition for successful full-stream decoding of any candidate pairs. -/
theorem collision_iff {p q : Nat} (hp : GeneralSieve.Prime p) (hq : GeneralSieve.Prime q) (hne : p ≠ q)
    (pairs : List (Nat × Nat)) :
    Proper (p*q) (stream (p*q) 1 (collisionStream pairs)) ↔
      ∃ xy ∈ pairs,
        ((xy.1 ≡ xy.2 [MOD p]) ∧ ¬ (xy.1 ≡ xy.2 [MOD q])) ∨
        ((xy.1 ≡ xy.2 [MOD q]) ∧ ¬ (xy.1 ≡ xy.2 [MOD p])) := by
  have hn : 1 < p*q := by
    have h₁ := hp.1
    have h₂ := hq.1
    exact Nat.one_lt_mul_iff.mpr ⟨by omega, by omega, by omega⟩
  rw [stream_all_moduli hn]
  constructor
  · rintro ⟨v, hv, hs⟩
    obtain ⟨xy, hxy, rfl⟩ := List.mem_map.mp hv
    use xy, hxy
    simpa only [Separates, dvd_delta_iff] using (gcd_proper_iff hp hq hne).mp hs
  · rintro ⟨xy, hxy, hs⟩
    refine ⟨delta xy.1 xy.2, List.mem_map.mpr ⟨xy,hxy,rfl⟩, (gcd_proper_iff hp hq hne).mpr ?_⟩
    simpa only [Separates, dvd_delta_iff] using hs

/-- Both square-root branches of a successful discriminant check.
The range guard protects natural subtraction. -/
def squareTerms (n k s : Nat) : List Nat :=
  let c := 4*k*n
  let d := Nat.sqrt (s*s-c)
  if c ≤ s*s ∧ d*d = s*s-c then [s-d,s+d] else []

/-- Each public pair specifies a multiplier and a candidate weighted sum. -/
def squareStream (n : Nat) (menu : List (Nat × Nat)) : List Nat :=
  menu.flatMap fun ks => squareTerms n ks.1 ks.2

/-- A square hit recovers the two complementary branches of the product 4kN. -/
theorem branches_multiply {n k s d : Nat} (hd : d ≤ s)
    (hit : s*s = 4*k*n + d*d) : (s-d)*(s+d) = 4*k*n := by
  have he : s - d + d = s := Nat.sub_add_cancel hd
  nlinarith [congrArg (fun x : Nat => x*(s+d)) he]

/-- If the two weighted factors sum to s, its public check emits both doubled
weighted factors. No order of the two weighted factors is assumed. -/
theorem weighted_branches (p q a b : Nat) :
    2*(a*p) ∈ squareTerms (p*q) (a*b) (a*p+b*q) ∧
    2*(b*q) ∈ squareTerms (p*q) (a*b) (a*p+b*q) := by
  let x := a*p
  let y := b*q
  have hc : 4*(a*b)*(p*q) = 4*x*y := by dsimp [x,y]; ring
  change 2*x ∈ squareTerms (p*q) (a*b) (x+y) ∧ 2*y ∈ squareTerms (p*q) (a*b) (x+y)
  unfold squareTerms
  rw [hc]
  dsimp only
  rcases le_total x y with h | h
  · let d := y-x
    have hd : x+d = y := Nat.add_sub_of_le h
    have hs : (x+y)*(x+y) = 4*x*y+d*d := by rw [← hd]; ring
    have ht : (x+y)*(x+y) - 4*x*y = d*d := by omega
    rw [ht, Nat.sqrt_eq]
    simp only [show 4*x*y ≤ (x+y)*(x+y) by omega, true_and, if_true,
      List.mem_cons, List.not_mem_nil, or_false]
    omega
  · let d := x-y
    have hd : y+d = x := Nat.add_sub_of_le h
    have hs : (x+y)*(x+y) = 4*x*y+d*d := by rw [← hd]; ring
    have ht : (x+y)*(x+y) - 4*x*y = d*d := by omega
    rw [ht, Nat.sqrt_eq]
    simp only [show 4*x*y ≤ (x+y)*(x+y) by omega, true_and, if_true,
      List.mem_cons, List.not_mem_nil, or_false]
    omega

/-- A finite menu containing the true weighted sum and a branch with an
exclusive divisor makes the one-gcd stream succeed. -/
theorem weighted_menu_hit {p q a b : Nat} (hp : GeneralSieve.Prime p) (hq : GeneralSieve.Prime q)
    (hne : p ≠ q) (menu : List (Nat × Nat))
    (covered : (a*b,a*p+b*q) ∈ menu) (clean : ¬ q ∣ 2*(a*p)) :
    Proper (p*q) (stream (p*q) 1 (squareStream (p*q) menu)) := by
  have hn : 1 < p*q := by
    have h₁ := hp.1
    have h₂ := hq.1
    exact Nat.one_lt_mul_iff.mpr ⟨by omega, by omega, by omega⟩
  apply (stream_all_moduli hn _).mpr
  refine ⟨2*(a*p), List.mem_flatMap.mpr ⟨_, covered, (weighted_branches p q a b).1⟩, ?_⟩
  apply (gcd_proper_iff hp hq hne).mpr
  exact Or.inl ⟨dvd_trans (Nat.dvd_mul_left p a) (Nat.dvd_mul_left (a*p) 2), clean⟩

/-- Harvey's public affine exponent agrees with a hidden weighted sum at p.
Fermat in the form x^p=x also covers the zero residue. -/
theorem harvey_field {p : Nat} [Fact p.Prime] (q a b : Nat) (x : ZMod p) :
    x^(a*(p*q)+b) = x^(a*q+b*p) := by
  calc
    x^(a*(p*q)+b) = (x^p)^(a*q) * x^b := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    _ = x^(a*q) * (x^p)^b := by rw [ZMod.pow_card]
    _ = x^(a*q+b*p) := by rw [← pow_mul, ← pow_add, Nat.mul_comm p b]

/-- The actual public residues may be reduced modulo N before comparison. -/
theorem harvey_public {p : Nat} (hp : p.Prime) (q a b x : Nat) :
    (x^(a*(p*q)+b) % (p*q)) ≡ (x^(a*q+b*p) % (p*q)) [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  have hc : x^(a*(p*q)+b) ≡ x^(a*q+b*p) [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simpa only [Nat.cast_pow] using harvey_field q a b (x : ZMod p)
  simpa only [Nat.ModEq, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right p q)] using hc

/-- Every weighted sum in a rectangular interval has a bounded baby index
and a bounded giant index. The endpoints and the two widths are public. -/
theorem index_rect {s c m w : Nat} (hm : 0 < m) (lo : c ≤ s) (hi : s-c < w*m) :
    ∃ i < m, ∃ j < w, i+c+j*m=s := by
  refine ⟨(s-c)%m,Nat.mod_lt _ hm,(s-c)/m,(Nat.div_lt_iff_lt_mul hm).mpr hi,?_⟩
  have h := Nat.mod_add_div (s-c) m
  rw [Nat.mul_comm m] at h
  omega

/-- Division by the public giant-step power brings a true weighted sum into
the baby table. A distinct residue at q is needed for a proper gcd. -/
theorem harvey_baby_giant {p : Nat} [Fact p.Prime] (q a b i c j m : Nat)
    (x : ZMod p) (hu : x ≠ 0) (cover : i+c+j*m=a*q+b*p) :
    x^(a*(p*q)+b) / x^(c+j*m) = x^i := by
  apply (div_eq_iff (pow_ne_zero _ hu)).mpr
  rw [harvey_field, ← pow_add]
  congr 1
  omega

/-- At the true affine mark, equality at the other prime is classified by
the order there. Integer differences allow either ordering of the weights. -/
theorem harvey_other_prime {q : Nat} [Fact q.Prime] (p a b : Nat) (u : (ZMod q)ˣ) :
    u^(a*(p*q)+b) = u^(a*q+b*p) ↔
      (orderOf u : Int) ∣ ((a : Int)-b)*((q : Int)-p) := by
  have hh : u^(a*(p*q)+b) = u^(a*p+b*q) := by
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, Nat.mul_comm p q] using
      harvey_field p a b (u : ZMod q)
  rw [hh, pow_eq_pow_iff_modEq, Nat.modEq_iff_dvd]
  push_cast
  ring_nf

/-- The other-prime test has a public exponent, suitable for a gcd computed
before constructing the row. This is an iff at the true weighted mark. -/
theorem harvey_public_route {q : Nat} [Fact q.Prime] (p a b : Nat) (hp : 0 < p)
    (u : (ZMod q)ˣ) :
    u^(a*(p*q)+b) = u^(a*q+b*p) ↔ (u^(p*q-1))^(delta a b)=1 := by
  rw [harvey_other_prime, ← pow_mul, ← orderOf_dvd_iff_pow_eq_one,
    ← Int.natCast_dvd_natCast]
  have hq := (Fact.out : q.Prime).one_lt
  have hn : 1 ≤ p*q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have ho : (orderOf u : Int) ∣ (q : Int)-1 := by
    have hv := Int.ofNat_dvd.mpr (ZMod.orderOf_units_dvd_card_sub_one u)
    simpa only [Int.natCast_sub (show 1 ≤ q by omega), Nat.cast_one] using hv
  have hc : (orderOf u : Int) ∣ ((a : Int)-b)*((q : Int)-p) -
        (-((a : Int)-b)*((p : Int)*q-1)) := by
    have he : ((a : Int)-b)*((q : Int)-p) -
        (-((a : Int)-b)*((p : Int)*q-1)) =
        (((a : Int)-b)*((p : Int)+1))*((q : Int)-1) := by ring
    rw [he]
    exact dvd_mul_of_dvd_right ho _
  rw [Int.dvd_iff_dvd_of_dvd_sub hc, Nat.cast_mul, Int.natCast_sub hn,
    Nat.cast_mul, Nat.cast_one]
  rcases le_total a b with h | h
  · rw [delta, max_eq_right h, min_eq_left h, Int.natCast_sub h]
    have e : (-((a : Int)-b))*((p : Int)*q-1) = ((p : Int)*q-1)*((b : Int)-a) := by ring
    rw [e]
  · rw [delta, max_eq_left h, min_eq_right h, Int.natCast_sub h]
    have e : (-((a : Int)-b))*((p : Int)*q-1) = -(((p : Int)*q-1)*((a : Int)-b)) := by ring
    rw [e, Int.dvd_neg]

end ResidueMenus
