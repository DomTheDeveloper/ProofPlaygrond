import ModularSieve
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.Linarith

/-! Exact size of the strongest factor-sum sieve at an odd prime modulus. -/
namespace Antiprime.ModularSieve

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Observable sums of the pairs of nonzero field elements whose product is c. -/
def sumSieve (c : F) : Finset F :=
  (Finset.univ.erase 0).image fun x => x + c / x

theorem mem_sumSieve_iff {c s : F} (hc : c ≠ 0) :
    s ∈ sumSieve c ↔ ∃ x y : F, x*y=c ∧ x+y=s := by
  simp only [sumSieve, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨x,c/x,by field_simp,h⟩
  · rintro ⟨x,y,hxy,hs⟩
    have hx : x ≠ 0 := by intro hz; simp [hz] at hxy; exact hc hxy.symm
    refine ⟨x,hx,?_⟩
    rw [← hxy, mul_div_cancel_left₀ _ hx, hs]

omit [Fintype F] [DecidableEq F] in
private theorem sum_value_iff {c x z : F} (hx : x ≠ 0) (hz : z ≠ 0) :
    z+c/z=x+c/x ↔ z=x ∨ z=c/x := by
  constructor
  · intro h
    field_simp at h
    have hh : (z-x)*(z*x-c)=0 := by linear_combination h
    rcases mul_eq_zero.mp hh with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr ((eq_div_iff hx).2 (sub_eq_zero.mp h2))
  · rintro (rfl | he)
    · rfl
    · have he' := (eq_div_iff hx).1 he
      field_simp
      linear_combination (z-x)*he'

/-- Double-count the fibers of the sum map. A diagonal pair contributes one
extra count; every fiber then has total weight two. -/
theorem double_card_sumSieve {c : F} (hc : c ≠ 0) :
    2 * (sumSieve c).card =
      (Finset.univ.erase (0:F)).card + (Finset.univ.filter fun x : F => x^2=c).card := by
  classical
  let t : Finset F := Finset.univ.erase 0
  let f (x : F) := x+c/x
  let w (x : F) : ℕ := 1+(if x^2=c then 1 else 0)
  have hweight (x : F) (hx : x ∈ t) :
      ∑ z ∈ t.filter (fun z => f z=f x), w z = 2 := by
    have xn : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have yn : c/x ≠ 0 := div_ne_zero hc xn
    have fiber : t.filter (fun z => f z=f x) = {x,c/x} := by
      ext z
      simp only [t, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fun ⟨hz,h⟩ => (sum_value_iff xn hz).1 h
      · intro h
        have hz : z ≠ 0 := h.elim (fun e => e ▸ xn) (fun e => e ▸ yn)
        exact ⟨hz, (sum_value_iff xn hz).2 h⟩
    rw [fiber]
    by_cases he : x=c/x
    · have hs : x^2=c := by simpa [pow_two] using (eq_div_iff xn).mp he
      simp [← he,w,hs]
    · have hs : x^2 ≠ c := by simpa [eq_div_iff xn, pow_two] using he
      have hy : (c/x)^2 ≠ c := by
        intro hyp
        apply hs
        field_simp at hyp
        exact hyp.symm
      simp [he,w,hs,hy]
  have image : sumSieve c=t.image f := rfl
  have all : ∑ x ∈ t, w x = t.card + (Finset.univ.filter fun x : F => x^2=c).card := by
    have hf : t.filter (fun x => x^2=c) = Finset.univ.filter (fun x : F => x^2=c) := by
      ext x
      simp only [t,Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,and_true,true_and,
        and_iff_right_iff_imp]
      intro h hz
      exact hc (by simpa [hz] using h.symm)
    simp [w, Finset.sum_add_distrib, hf]
  rw [image, ← all, ← Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem f hx) w]
  calc
    2 * (t.image f).card = ∑ _ ∈ t.image f, 2 := by simp [Nat.mul_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s hs
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hs
      exact (hweight x hx).symm

theorem prime_sum_card (p N : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hc : (N : ZMod p) ≠ 0) :
    2 * ((sumSieve (N : ZMod p)).card : ℤ) = (p : ℤ) + legendreSym p N := by
  have h := double_card_sumSieve hc
  have hr := legendreSym.card_sqrts (p:=p) hp (N : ℤ)
  have size : (Finset.univ.erase (0 : ZMod p)).card = p-1 := by
    simp [Finset.card_erase_of_mem, ZMod.card]
  rw [size] at h
  have hroots : ((Finset.univ.filter fun x : ZMod p => x^2=(N : ZMod p)).card : ℤ) =
      legendreSym p N + 1 := by simpa only [Set.toFinset_ofPred, Int.cast_natCast] using hr
  have hn := (Fact.out : p.Prime).one_le
  have h' := congrArg (fun x : ℕ => (x:ℤ)) h
  push_cast [Nat.cast_sub hn] at h'
  linarith

/-- Over a field, the product and sum determine the pair up to exchange. -/
theorem same_product_sum {K : Type*} [Field K] {x y u v : K}
    (hm : x*y=u*v) (hs : x+y=u+v) :
    (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  have hz : (x-u)*(x-v)=0 := by linear_combination x*hs-hm
  rcases mul_eq_zero.mp hz with h | h
  · have hx := sub_eq_zero.mp h
    exact Or.inl ⟨hx, by linear_combination hs-hx⟩
  · have hx := sub_eq_zero.mp h
    exact Or.inr ⟨hx, by linear_combination hs-hx⟩

/-- At fixed product, every swap-invariant predicate over a field factors
through the sum coordinate. The displayed predicate also rejects sums with no
pair, as appropriate for the exact projection. -/
theorem symmetric_sieve_factors_through_sum {K : Type*} [Field K]
    (W : K → K → Prop) (symm : ∀ x y, W x y → W y x) (c : K) :
    ∃ V : K → Prop, ∀ x y, x*y=c → (W x y ↔ V (x+y)) := by
  refine ⟨fun s => ∃ u v, u*v=c ∧ u+v=s ∧ W u v, ?_⟩
  intro x y h
  constructor
  · intro hx
    exact ⟨x,y,h,rfl,hx⟩
  · rintro ⟨u,v,hm,hs,hw⟩
    rcases same_product_sum (hm.trans h.symm) hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hw
    · exact symm _ _ hw

/-- Modulo 15, swapping at just one CRT component preserves the sum and
product while changing the unordered pair. -/
theorem composite_sum_collision :
    (1:ZMod 15)*2=11*7 ∧ (1:ZMod 15)+2=11+7 ∧
      (1:ZMod 15)≠11 ∧ (1:ZMod 15)≠7 := by decide

end Antiprime.ModularSieve
