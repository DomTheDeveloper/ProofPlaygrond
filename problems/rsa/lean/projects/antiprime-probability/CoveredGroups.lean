import AntiprimeProbability
import Chain
import DyadicArithmetic

/-! # Exact covered failure count on the original group elements -/
namespace Antiprime.CoveredGroups

private theorem fiberPullback {A B : Type*} [Finite A] [Finite B]
    (f : A → B) (P : B → Prop) (t : ℕ)
    (uniform : ∀ y, Nat.card {x : A // f x=y}=t) :
    Nat.card {x : A // P (f x)} = Nat.card {y : B // P y}*t := by
  classical
  let _ : Fintype {y : B // P y} := Fintype.ofFinite _
  have eq := Equiv.sigmaSubtypeFiberEquivSubtype f (p := fun x => P (f x)) (q := P)
    (fun _ => Iff.rfl)
  rw [← Nat.card_congr eq, Nat.card_sigma, Nat.card_eq_fintype_card (α := {y : B // P y})]
  simp [uniform]

private def pairFiber {A B C D : Type*} (f : A → C) (g : B → D) (z : C × D) :
    {v : A × B // (f v.1,g v.2)=z} ≃
      {x : A // f x=z.1} × {y : B // g y=z.2} where
  toFun v := (⟨v.val.1,congrArg Prod.fst v.property⟩,⟨v.val.2,congrArg Prod.snd v.property⟩)
  invFun v := ⟨(v.1.val,v.2.val),Prod.ext v.1.property v.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private abbrev kernelOf (G : Type*) [CommGroup G] (E : ℕ) :=
  (powMonoidHom E : G →* G).ker

private abbrev imageOf (G : Type*) [CommGroup G] (u : ℕ) :=
  (powMonoidHom u : G →* G).range

private abbrev toImage (G : Type*) [CommGroup G] (u : ℕ) :=
  (powMonoidHom u : G →* G).rangeRestrict

private theorem fiberInImage (G : Type*) [CommGroup G] [Finite G] [IsCyclic G]
    (u : ℕ) (y : imageOf G u) :
    Nat.card {x : G // toImage G u x = y} = (Nat.card G).gcd u := by
  obtain ⟨a, rfl⟩ := (powMonoidHom u : G →* G).rangeRestrict_surjective y
  let eq : {x : G // toImage G u x = toImage G u a} ≃ {x : G // x^u = a^u} :=
    Equiv.subtypeEquivRight (fun x => Subtype.ext_iff)
  exact (Nat.card_congr eq).trans (Antiprimes.Residual.equal_power_fibers u a)

/-- Joint-kernel points with identical orders after the odd power. -/
def jointMiss {G H : Type*} [Group G] [Group H] (E u : ℕ) (z : G × H) : Prop :=
  z.1^E=1 ∧ z.2^E=1 ∧ orderOf (z.1^u)=orderOf (z.2^u)

private theorem imageOrder {G : Type*} [CommGroup G] (E u : ℕ)
    (x : kernelOf G E) :
    orderOf (toImage (kernelOf G E) u x) = orderOf ((x:G)^u) := by
  rw [← Subgroup.orderOf_coe (toImage (kernelOf G E) u x)]
  change orderOf (x^u) = _
  rw [← Subgroup.orderOf_coe (x^u), SubgroupClass.coe_pow]

private def restrictToKernels (G H : Type*) [CommGroup G] [CommGroup H] (E u : ℕ) :
    {z : G×H // jointMiss E u z} ≃
      {z : (kernelOf G E) × (kernelOf H E) //
        orderOf (toImage (kernelOf G E) u z.1) =
        orderOf (toImage (kernelOf H E) u z.2)} where
  toFun z := by
    refine ⟨(⟨z.val.1,z.property.1⟩,⟨z.val.2,z.property.2.1⟩),?_⟩
    simpa only [imageOrder] using z.property.2.2
  invFun z := by
    refine ⟨(z.val.1.val,z.val.2.val),z.val.1.property,z.val.2.property,?_⟩
    simpa only [imageOrder] using z.property
  left_inv _ := rfl
  right_inv _ := rfl

/-- The original sample space is G×H. The common public-power kernel order is
2^e h; the odd exponent u is divisible by h. No sampled element is assumed
to belong to the joint kernel. -/
theorem count_jointMiss (G H : Type*) [CommGroup G] [CommGroup H]
    [Finite G] [Finite H] [IsCyclic G] [IsCyclic H]
    (E u e h : ℕ) (hu : Odd u) (hh : 0<h) (hd : h ∣ u)
    (hG : (Nat.card G).gcd E = 2^e*h) (hH : (Nat.card H).gcd E = 2^e*h) :
    3 * Nat.card {z : G×H // jointMiss E u z} = (4^e+2)*(h*h) := by
  classical
  let A := kernelOf G E
  let B := kernelOf H E
  let C := imageOf A u
  let D := imageOf B u
  let P (z : C × D) := orderOf z.1 = orderOf z.2
  let f (z : A × B) : C × D := (toImage A u z.1,toImage B u z.2)
  have sizeA : Nat.card A=2^e*h := (IsCyclic.card_powMonoidHom_ker G E).trans hG
  have sizeB : Nat.card B=2^e*h := (IsCyclic.card_powMonoidHom_ker H E).trans hH
  have gcd : (2^e*h).gcd u = h := by
    rw [((Nat.coprime_two_left.mpr hu).pow_left e).gcd_mul_left_cancel, Nat.gcd_eq_left hd]
  have rangeA : Nat.card C = 2^e := by
    rw [show Nat.card C = Nat.card A/(Nat.card A).gcd u from IsCyclic.card_powMonoidHom_range A u,
        sizeA, gcd, Nat.mul_div_cancel _ hh]
  have rangeB : Nat.card D = 2^e := by
    rw [show Nat.card D = Nat.card B/(Nat.card B).gcd u from IsCyclic.card_powMonoidHom_range B u,
        sizeB, gcd, Nat.mul_div_cancel _ hh]
  have times : ∀ y : C×D, Nat.card {z : A×B // f z=y} = h*h := by
    intro y
    rw [Nat.card_congr (pairFiber (toImage A u) (toImage B u) y), Nat.card_prod,
        fiberInImage A, fiberInImage B, sizeA,sizeB,gcd]
  let _ : Fintype C := Fintype.ofFinite C
  let _ : Fintype D := Fintype.ofFinite D
  have tieCount : 3*Nat.card {y : C×D // P y} = 4^e+2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact Dyadic.three_mul_ties C D e
      (Nat.card_eq_fintype_card.symm.trans rangeA) (Nat.card_eq_fintype_card.symm.trans rangeB)
  rw [Nat.card_congr (restrictToKernels G H E u), show Nat.card {z : A×B // P (f z)} =
      Nat.card {y : C×D // P y} * (h*h) from fiberPullback f P _ times,
      ← Nat.mul_assoc, tieCount]

/-- Exact probability for the literal combined dyadic and residual checkpoints,
with the original independent uniform draws over all elements of G and H. -/
theorem covered_probability (G H : Type*) [CommGroup G] [CommGroup H]
    [Finite G] [Finite H] [IsCyclic G] [IsCyclic H]
    (u s e h a b : ℕ) (hu : Odd u) (ho : Odd h)
    (hG : (Nat.card G).gcd (u*2^s) = 2^e*h)
    (hH : (Nat.card H).gcd (u*2^s) = 2^e*h)
    (hg : Nat.card G/(2^e*h)=a) (hb : Nat.card H/(2^e*h)=b)
    (hc : a.Coprime b) (steps : List ℕ)
    (hs : ∀ z ∈ steps, Stage.primePower z) (hcover : a ∣ steps.prod ∨ b ∣ steps.prod) :
    1 - (Nat.card {z : G×H // ¬Chain.wins z.1 z.2 u s steps} : ℚ)/Nat.card (G×H) =
      1 - ((4:ℚ)^e+2)/(3*4^e*(a*b)) := by
  have hd : 2^e*h ∣ u*2^s := hG ▸ Nat.gcd_dvd_right _ _
  obtain ⟨hdu,hh,_⟩ := DyadicArithmetic.parts_of_dvd hd ho hu
  have imG : Nat.card (imageOf G (u*2^s)) = a := by
    rw [IsCyclic.card_powMonoidHom_range,hG,hg]
  have imH : Nat.card (imageOf H (u*2^s)) = b := by
    rw [IsCyclic.card_powMonoidHom_range,hH,hb]
  let eq : {z : G×H // ¬Chain.wins z.1 z.2 u s steps} ≃
      {z : G×H // jointMiss (u*2^s) u z} :=
    Equiv.subtypeEquivRight (fun z =>
      Chain.miss_iff_of_image_sizes z.1 z.2 u s a b steps imG imH hc hs hcover)
  have count := count_jointMiss G H (u*2^s) u e h hu hh hdu hG hH
  have countQ : 3*(Nat.card {z : G×H // jointMiss (u*2^s) u z} : ℚ) =
        ((4:ℚ)^e+2)*(h*h) := by exact_mod_cast count
  have cq : (Nat.card {z : G×H // jointMiss (u*2^s) u z} : ℚ) =
      ((4:ℚ)^e+2)*(h*h)/3 := by linarith
  have cardG : Nat.card G = a*(2^e*h) := by
    rw [← hg,Nat.div_mul_cancel (hG ▸ Nat.gcd_dvd_left _ _)]
  have cardH : Nat.card H = b*(2^e*h) := by
    rw [← hb,Nat.div_mul_cancel (hH ▸ Nat.gcd_dvd_left _ _)]
  have apos : a ≠ 0 := by
    intro az
    have := Nat.card_pos (α := G)
    simp [az] at cardG
    omega
  have bpos : b ≠ 0 := by
    intro bz
    have := Nat.card_pos (α := H)
    simp [bz] at cardH
    omega
  rw [Nat.card_congr eq,cq,Nat.card_prod,cardG,cardH]
  push_cast
  have hp : (4:ℚ)^e = ((2:ℚ)^e)^2 := by
    rw [show (4:ℚ)=2^2 by norm_num, ← pow_mul, mul_comm 2 e, pow_mul]
  rw [hp]
  field_simp [apos,bpos,hh.ne']

end Antiprime.CoveredGroups
