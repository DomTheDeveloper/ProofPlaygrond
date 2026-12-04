import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Ring.Nat

/-! Additive rectangle covers and the number of explicitly charged source atoms. -/
namespace Antiprime.RectangleCost

abbrev Rectangle := Finset ℕ × Finset ℕ

def values (r : Rectangle) : Finset ℕ :=
  (r.1.product r.2).image fun xy => xy.1+xy.2

def unionValues : List Rectangle → Finset ℕ
  | [] => ∅
  | r::rest => values r ∪ unionValues rest

def sourceCost : List Rectangle → ℕ
  | [] => 0
  | r::rest => r.1.card + r.2.card + sourceCost rest

theorem card_values_le (r : Rectangle) : (values r).card ≤ r.1.card*r.2.card :=
  Finset.card_image_le.trans (Finset.card_product ..).le

theorem four_mul_le_square (a b : ℕ) : 4*(a*b) ≤ (a+b)^2 := by
  simpa only [Nat.mul_assoc] using four_mul_le_sq_add a b

theorem charge (R : List Rectangle) : 4*(unionValues R).card ≤ (sourceCost R)^2 := by
  induction R with
  | nil => simp [unionValues,sourceCost]
  | cons r rs ih =>
    have h := Finset.card_union_le (values r) (unionValues rs)
    have a := card_values_le r
    have b := four_mul_le_square r.1.card r.2.card
    simp only [unionValues, sourceCost]
    calc
      _ ≤ 4*(r.1.card*r.2.card + (unionValues rs).card) :=
        Nat.mul_le_mul_left _ (h.trans (Nat.add_le_add_right a _))
      _ = _ := Nat.mul_add 4 _ _
      _ ≤ (r.1.card+r.2.card)^2+(sourceCost rs)^2 := Nat.add_le_add b ih
      _ ≤ _ := by rw [add_sq (r.1.card+r.2.card) (sourceCost rs)]; omega

/-- Every required target is charged, even if rectangles include additional integers. -/
theorem cover_cost {S : Finset ℕ} (R : List Rectangle) (cover : S⊆unionValues R) :
    4*S.card ≤ (sourceCost R)^2 :=
  (Nat.mul_le_mul_left 4 (Finset.card_le_card cover)).trans (charge R)

/-- A rectangular table of different required integers costs its full cardinality. -/
theorem separated_cost {J M : ℕ} (key : ℕ × ℕ → ℕ)
    (unique : Set.InjOn key ((Finset.range J).product (Finset.range M) : Set (ℕ×ℕ)))
    (R : List Rectangle)
    (mem : ∀ j<J, ∀ i<M, key (j,i)∈unionValues R) :
    4*(J*M) ≤ (sourceCost R)^2 := by
  let ids := (Finset.range J).product (Finset.range M)
  have sub : ids.image key ⊆ unionValues R := by
    intro n hn
    obtain ⟨⟨j,i⟩,h,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hj,hi⟩ := Finset.mem_product.mp h
    exact mem j (Finset.mem_range.mp hj) i (Finset.mem_range.mp hi)
  have hsize : (ids.image key).card = J*M := by
    rw [Finset.card_image_of_injOn unique]
    simp
  exact hsize ▸ cover_cost R sub

end Antiprime.RectangleCost

namespace Antiprime.RectangleCost

def rankRow (j t : ℕ) := 2^j + t % 2^j
def rankOffset (j t : ℕ) := t / 2^j

private theorem row_bounds (j t : ℕ) :
    2^j ≤ rankRow j t ∧ rankRow j t < 2^(j+1) := by
  have h := Nat.mod_lt t (Nat.two_pow_pos j)
  simp only [rankRow, pow_succ]
  omega

private theorem rank_offset_bound {B j t : ℕ} (ht : t < B^2/2) :
    rankOffset j t ≤ B^2/rankRow j t := by
  have bounds := row_bounds j t
  have pos : 0 < rankRow j t := (Nat.two_pow_pos j).trans_le bounds.1
  apply (Nat.le_div_iff_mul_le pos).2
  have row_le : rankRow j t ≤ 2^j*2 := by simpa [pow_succ] using bounds.2.le
  have mul_le := Nat.mul_le_mul_left (rankOffset j t) row_le
  have div_le : rankOffset j t * 2^j ≤ t := Nat.div_mul_le_self _ _
  rw [← Nat.mul_assoc] at mul_le
  omega

/-- Different positive ranks are separated by more than every allowed offset. -/
def separatedKey (B : ℕ) (jt : ℕ×ℕ) :=
  rankOffset jt.1 jt.2 + (2*B^2+1)*rankRow jt.1 jt.2

private theorem unpack_rank {B j t : ℕ} (ht : t < B^2/2) :
    separatedKey B (j,t) / (2*B^2+1) = rankRow j t := by
  have ho : rankOffset j t ≤ t := Nat.div_le_self _ _
  have hs : rankOffset j t < 2*B^2+1 := by omega
  simp only [separatedKey, Nat.add_mul_div_left _ _ (Nat.succ_pos _),
    Nat.div_eq_of_lt hs, Nat.zero_add]

private theorem rank_unique {j k t u : ℕ} (h : rankRow j t = rankRow k u) : j=k := by
  have bj := row_bounds j t
  have bk := row_bounds k u
  rcases lt_trichotomy j k with w|w|w
  · have hl : 2^(j+1) ≤ 2^k := Nat.pow_le_pow_right (by decide) w
    omega
  · exact w
  · have hl : 2^(k+1) ≤ 2^j := Nat.pow_le_pow_right (by decide) w
    omega

/-- Explicit worst-case rank windows: every full dyadic block contains at least
`B² / 2` different nonnegative offsets, with an injective, mixed-radix encoding. -/
theorem dyadic_rank_cost {B J : ℕ} (levels : 2^J ≤ B+1) (R : List Rectangle)
    (cover : ∀ i, 1 ≤ i → i ≤ B → ∀ d, d ≤ B^2/i → d+(2*B^2+1)*i ∈ unionValues R) :
    4*(J*(B^2/2)) ≤ (sourceCost R)^2 := by
  refine separated_cost (separatedKey B) ?unique R ?mem
  case mem =>
    intro j hj t ht
    have bounds := row_bounds j t
    have hl : 2^(j+1) ≤ 2^J := Nat.pow_le_pow_right (by decide) hj
    have hp := Nat.two_pow_pos j
    exact cover (rankRow j t) (by omega) (by omega) (rankOffset j t) (rank_offset_bound ht)
  case unique =>
    rintro ⟨j,t⟩ hjt ⟨k,u⟩ hku eq
    have ht := Finset.mem_range.mp (Finset.mem_product.mp hjt).2
    have hu := Finset.mem_range.mp (Finset.mem_product.mp hku).2
    have hr := congrArg (fun n => n/(2*B^2+1)) eq
    change separatedKey B (j,t) / _ = separatedKey B (k,u) / _ at hr
    rw [unpack_rank ht, unpack_rank hu] at hr
    obtain rfl := rank_unique hr
    have hd : rankOffset j t = rankOffset j u := by
      change rankOffset j t + _ * rankRow j t = rankOffset j u + _ * rankRow j u at eq
      rw [hr] at eq
      exact Nat.add_right_cancel eq
    have hm : t % 2^j = u % 2^j := Nat.add_left_cancel hr
    change t / 2^j = u / 2^j at hd
    have tt := Nat.mod_add_div t (2^j)
    rw [hm, hd, Nat.mod_add_div] at tt
    simp [tt]

end Antiprime.RectangleCost

namespace Antiprime.RectangleCost

open scoped BigOperators

/-- Zero-based rank `k` describes a window of radius `B²/(k+1)`. -/
def winRadius (B k : ℕ) := B^2/(k+1)

/-- The center in rank `k` is `(2B²+1)k+B²`.  A window is indexed from its left endpoint. -/
def winKey (B : ℕ) (p : (Σ _ : ℕ, ℕ)) :=
  B^2-winRadius B p.1+p.2+(2*B^2+1)*p.1

private theorem window_unpack {B k x : ℕ} (hx : x < 2*winRadius B k+1) :
    winKey B ⟨k,x⟩ / (2*B^2+1) = k := by
  have hr : winRadius B k ≤ B^2 := Nat.div_le_self _ _
  have hs : B^2-winRadius B k+x < 2*B^2+1 := by omega
  simp only [winKey, Nat.add_mul_div_left _ _ (Nat.succ_pos _),
    Nat.div_eq_of_lt hs, Nat.zero_add]

/-- Sharp information bound for a separated rank instance, with the full width of every row. -/
theorem separated_window_cost (B : ℕ) (R : List Rectangle)
    (cover : ∀ k < B, ∀ x < 2*winRadius B k+1, winKey B ⟨k,x⟩ ∈ unionValues R) :
    4*(∑ k ∈ Finset.range B, (2*winRadius B k+1)) ≤ (sourceCost R)^2 := by
  let ids : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.range B).sigma fun k => Finset.range (2*winRadius B k+1)
  have sub : ids.image (winKey B) ⊆ unionValues R := by
    intro n hn
    obtain ⟨⟨k,x⟩,h,rfl⟩ := Finset.mem_image.mp hn
    have hm := Finset.mem_sigma.mp h
    exact cover k (Finset.mem_range.mp hm.1) x (Finset.mem_range.mp hm.2)
  have hinj : Set.InjOn (winKey B) (ids : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨k,x⟩ h1 ⟨l,y⟩ h2 heq
    have hx := Finset.mem_range.mp (Finset.mem_sigma.mp h1).2
    have hy := Finset.mem_range.mp (Finset.mem_sigma.mp h2).2
    have hk := congrArg (fun n => n/(2*B^2+1)) heq
    change winKey B ⟨k,x⟩ / _ = winKey B ⟨l,y⟩ / _ at hk
    rw [window_unpack hx, window_unpack hy] at hk
    change k = l at hk
    subst l
    have he : B^2-winRadius B k+x = B^2-winRadius B k+y := Nat.add_right_cancel heq
    have hxy := Nat.add_left_cancel he
    subst y
    rfl
  have h := cover_cost R sub
  simpa [Finset.card_image_of_injOn hinj, ids, Finset.card_sigma] using h

end Antiprime.RectangleCost
