module

public import FactoringAux.Pieces
public import Mathlib.Data.ZMod.Defs

/-! The signed Walsh transform of the three-bit crossing from FactoringAux.Cross.
After the far pair is written as (v,u), the two coefficients over F3 select
the zero and nonzero Walsh frequencies respectively. -/

@[expose] public section

namespace Factoring.Three.Block

open Factoring.Aux Finset

abbrev F := ZMod 3
abbrev Pair := Blk × Blk
def zero : Blk := zeroBits 3
def key (a : Pair) := bxor a.1 a.2
def sign (a : Pair) : F := (sgn a.1 a.2 : F)
def chiBits (a b c i j k : Bool) : F :=
  if (a && i) ^^ (b && j) ^^ (c && k) then -1 else 1
def character (a f : Blk) : F := chiBits (a 0) (a 1) (a 2) (f 0) (f 1) (f 2)

private def triples : Blk ≃ Bool × Bool × Bool where
  toFun f := (f 0, f 1, f 2)
  invFun u i := if i = 0 then u.1 else if i = 1 then u.2.1 else u.2.2
  left_inv f := (blk_eq_iff _ _).mpr ⟨rfl, rfl, rfl⟩
  right_inv u := by rcases u with ⟨x,y,z⟩; rfl

private theorem tripleOrth : ∀ a b c d e f : Bool,
    (∑ i : Bool, ∑ j : Bool, ∑ k : Bool, chiBits a b c i j k * chiBits d e f i j k) =
        if a=d ∧ b=e ∧ c=f then (2:F) else 0 := by decide +kernel

private theorem charOrth (a b : Blk) :
    (∑ f : Blk, character a f * character b f) = if a = b then (2:F) else 0 := by
  rw [← triples.symm.sum_comp (fun f => character a f * character b f)]
  simp_rw [Fintype.sum_prod_type]
  change (∑ i : Bool, ∑ j : Bool, ∑ k : Bool, chiBits _ _ _ i j k * chiBits _ _ _ i j k) = _
  rw [tripleOrth]
  by_cases he : a = b
  · subst b; simp
  · have hn := mt (blk_eq_iff a b).2 he
    simp [he,hn]

theorem signSq (a : Pair) : sign a * sign a = 1 := by
  simpa only [sign, Int.cast_mul, Int.cast_one] using
    congrArg (fun x : ℤ => (x:F)) (sgn_mul_self a.1 a.2)

def basis (a h : Pair) : F :=
  if key a = h.1 then sign a * character a.2 h.2 else 0

theorem keyInj {a b : Pair} (hk : key a = key b) (hb : a.2 = b.2) : a = b := by
  obtain ⟨x,y⟩ := a
  obtain ⟨v,u⟩ := b
  change y = u at hb
  subst u
  have hxy : x = v := by
    funext j
    have hh := congrFun hk j
    change (x j ^^ y j) = (v j ^^ y j) at hh
    cases h : y j <;> simpa [h] using hh
  subst v
  rfl

/-- The Gram matrix is 2I because eight is two in F3. -/
theorem basisGram (a b : Pair) :
    ∑ h : Pair, basis a h * basis b h = if a = b then (2:F) else 0 := by
  rw [Fintype.sum_prod_type]
  by_cases hk : key a = key b
  · have hsum : ∑ k : Blk, ∑ j : Blk, basis a (k,j) * basis b (k,j) =
        ∑ j : Blk, basis a (key a,j) * basis b (key a,j) := by
      apply Finset.sum_eq_single (key a)
      · intro k _ h; simp [basis, Ne.symm h]
      · simp
    rw [hsum]
    simp only [basis, hk, ite_true]
    have hsep : ∑ j : Blk, sign a * character a.2 j * (sign b * character b.2 j) =
        (sign a * sign b) * ∑ j : Blk, character a.2 j * character b.2 j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsep, charOrth]
    by_cases hb : a.2 = b.2
    · obtain rfl := keyInj hk hb
      simp [signSq]
    · have hne : a ≠ b := fun e => hb (congrArg Prod.snd e)
      simp [hb,hne]
  · have hne : a ≠ b := fun e => hk (congrArg key e)
    rw [ite_eq_right hne]
    apply Finset.sum_eq_zero
    intro k _
    by_cases h : key a = k
    · have hbn : key b ≠ k := fun e => hk (h.trans e.symm)
      simp [basis,hbn]
    · simp [basis,h]

def rowR (a b : Pair) : F := (Rx a.1 a.2 b.2 b.1 : F)
def rowC (a b : Pair) : F := (Cx a.1 a.2 b.2 b.1 : F)

theorem rZero (a b : Pair) :
    ∑ k : Blk, basis a (k,zero) * basis b (k,zero) = rowR a b := by
  unfold rowR
  rw [Rx_eq]
  have hz : ∀ j, character j zero = 1 := by simp [character,chiBits,zero,zeroBits]
  have hs : ∑ k : Blk, basis a (k,zero) * basis b (k,zero) =
      basis a (key a,zero) * basis b (key a,zero) := by
    apply Finset.sum_eq_single (key a)
    · intro k _ h; simp [basis,Ne.symm h]
    · simp
  rw [hs]
  by_cases hk : key a = key b
  · have hp : bxor a.1 a.2 = bxor b.1 b.2 := hk
    simp [basis,hk,hz,hp,sign]
  · have hp : bxor a.1 a.2 ≠ bxor b.1 b.2 := hk
    simp [basis,Ne.symm hk,hp,hz]

theorem totalRC (a b : Pair) : rowR a b + rowC a b = if a=b then (2:F) else 0 := by
  have h := congrArg (fun z : ℤ => (z:F)) (crossing a.1 a.2 b.2 b.1)
  by_cases he : a=b
  · subst b; simpa [rowR,rowC] using h
  · have hn : ¬(a.1=b.1 ∧ a.2=b.2) := fun hh => he (Prod.ext hh.1 hh.2)
    simpa [rowR,rowC,he,hn] using h

theorem cNonzero (a b : Pair) :
    ∑ k : Blk, ∑ j ∈ univ.erase zero, basis a (k,j) * basis b (k,j) = rowC a b := by
  have all := basisGram a b
  rw [Fintype.sum_prod_type] at all
  have split : (∑ k : Blk, ∑ j ∈ univ.erase zero, basis a (k,j) * basis b (k,j)) +
      (∑ k : Blk, basis a (k,zero) * basis b (k,zero)) =
        ∑ k : Blk, ∑ j : Blk, basis a (k,j) * basis b (k,j) := by
    rw [← Finset.sum_add_distrib]
    exact sum_congr rfl (fun _ _ => sum_erase_add _ _ (mem_univ zero))
  rw [rZero,all,← totalRC] at split
  linear_combination split

/-- Representation indexed by all 64 modes with a selected frequency bit. -/
theorem modeParts (a b : Pair) :
    (∑ z : Pair, if z.2=zero then basis a z * basis b z else 0) = rowR a b ∧
    (∑ z : Pair, if z.2≠zero then basis a z * basis b z else 0) = rowC a b := by
  constructor
  · simpa [Fintype.sum_prod_type] using rZero a b
  · rw [Fintype.sum_prod_type, ← cNonzero]
    apply sum_congr rfl
    intro k _
    rw [← sum_filter]
    congr 1

#print axioms basisGram
#print axioms modeParts

end Factoring.Three.Block
