import Reverse.AffineCoordinates
/-! Arithmetic normalization of the actual odd modular partner.
    By Dom the Developer. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace ReverseRoutes.DegreeBridge
open ReverseRoutes.Degree
open ReverseRoutes.Principal
open ReverseRoutes.Algebra

/-- The free sign bit (bit one) is placed last; other bits retain their order. -/
def oddEncode (m : Nat) (w : Cube (m+1)) : Nat :=
  1+(if w.2 then 2 else 0)+4*encode m w.1

def oddDecode (m x : Nat) : Cube (m+1) := (decode m (x/4),x.testBit 1)

theorem pow_add_two (m : Nat) : (2:Nat)^(m+2)=4*2^m := by
  simp only [Nat.pow_add]; omega

theorem oddEncode_bound (m : Nat) (w : Cube (m+1)) : oddEncode m w<2^(m+2) := by
  rcases w with ⟨v,s⟩
  have h:=encode_bound m v
  rw [pow_add_two]
  cases s <;> simp only [oddEncode,ite_true,Bool.false_eq_true,ite_false] <;> omega

theorem oddEncode_odd (m : Nat) (w : Cube (m+1)) : oddEncode m w%2=1 := by
  rcases w with ⟨v,s⟩
  cases s <;> simp [oddEncode,Nat.add_mod,Nat.mul_mod]

theorem oddDecode_oddEncode (m : Nat) (w : Cube (m+1)) : oddDecode m (oddEncode m w)=w := by
  rcases w with ⟨v,s⟩
  cases s with
  | false =>
    change (decode m ((1+4*encode m v)/4),(1+4*encode m v).testBit 1)=(v,false)
    have hd : (1+4*encode m v)/4=encode m v := by omega
    have hb : (1+4*encode m v)/2%2=0 := by omega
    simp only [hd,decode_encode,Nat.testBit_eq_decide_div_mod_eq,Nat.pow_one,hb]
    rfl
  | true =>
    change (decode m ((3+4*encode m v)/4),(3+4*encode m v).testBit 1)=(v,true)
    have hd : (3+4*encode m v)/4=encode m v := by omega
    have hb : (3+4*encode m v)/2%2=1 := by omega
    simp only [hd,decode_encode,Nat.testBit_eq_decide_div_mod_eq,Nat.pow_one,hb]
    rfl

theorem oddEncode_oddDecode (m x : Nat) (hx : x%2=1) (hb : x<2^(m+2)) :
    oddEncode m (oddDecode m x)=x := by
  rw [pow_add_two] at hb
  have hd : x/4<2^m := by omega
  simp only [oddEncode,oddDecode,encode_decode,Nat.mod_eq_of_lt hd,
    Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : x/2%2=1 <;> simp [h] <;> omega

theorem oddEncode_injective (m : Nat) (u v : Cube (m+1)) (h : oddEncode m u=oddEncode m v) :
    u=v := by
  have hh:=congrArg (oddDecode m) h
  simpa only [oddDecode_oddEncode] using hh

/-- Direct odd inverse formula: this is the original modular partner, prior to normalization. -/
def oddPartnerNat (N : Int) (m : Nat) (w : Cube (m+1)) : Nat :=
  ((N*geometric (-2*((oddEncode m w:Int)/2)) (m+2))%modTwo (m+2)).toNat

def oddPartner (N : Int) (m : Nat) (w : Cube (m+1)) : Cube (m+1) :=
  oddDecode m (oddPartnerNat N m w)

theorem oddPartnerNat_cast (N : Int) (m : Nat) (w : Cube (m+1)) :
    (oddPartnerNat N m w:Int)=
      (N*geometric (-2*((oddEncode m w:Int)/2)) (m+2))%modTwo (m+2) := by
  apply Int.toNat_of_nonneg
  exact Int.emod_nonneg _ (Int.ne_of_gt (Int.pow_pos (by decide)))

theorem oddPartnerNat_bound (N : Int) (m : Nat) (w : Cube (m+1)) :
    oddPartnerNat N m w<2^(m+2) := by
  have hp : (0:Int)<modTwo (m+2) := Int.pow_pos (by decide)
  have h:=Int.emod_lt_of_pos (N*geometric (-2*((oddEncode m w:Int)/2)) (m+2)) hp
  rw [← oddPartnerNat_cast] at h
  have hpow : ((2^(m+2):Nat):Int)=(2:Int)^(m+2) := by simp
  change (oddPartnerNat N m w:Int)<(2:Int)^(m+2) at h
  rw [← hpow] at h
  omega

theorem oddPartnerNat_iff (N : Int) (m : Nat) (w : Cube (m+1)) (q : Int) :
    ((oddEncode m w:Int)*q)%modTwo (m+2)=N%modTwo (m+2) ↔
      q%modTwo (m+2)=(oddPartnerNat N m w:Int) := by
  have ho:=oddEncode_odd m w
  have hi : (oddEncode m w:Int)=1+2*((oddEncode m w:Int)/2) := by omega
  rw [oddPartnerNat_cast]
  have hh:=geometric_partner_iff N ((oddEncode m w:Int)/2) q (m+2)
  rw [← hi] at hh
  exact hh

theorem principal_product_congr (a x y : Int) (m : Nat) (h : Compatible a m x y) :
    ((1+4*x)*(1+4*y))%modTwo (m+2)=(1+4*a)%modTwo (m+2) := by
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  have hh:=Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h
  have he : (1+4*x)*(1+4*y)-(1+4*a)=4*(x+y+4*x*y-a) := by grind
  have hm : modTwo (m+2)=4*modTwo m := by simp only [modTwo,Int.pow_add]; grind
  rw [he,hm,Int.mul_emod_mul_of_pos _ _ (by decide),hh]
  rfl


def signedValue (s : Bool) (x : Int) : Int := if s then -x else x

def signedTarget (a : Int) (c : Bool) : Int := signedValue c (1+4*a)

theorem signedValue_mul (s t : Bool) (x y : Int) :
    signedValue s x*signedValue t y=signedValue (s ^^ t) (x*y) := by
  cases s <;> cases t <;> simp [signedValue] <;> grind

theorem signedValue_mod_congr (s : Bool) (x y M : Int) (h : x%M=y%M) :
    signedValue s x%M=signedValue s y%M := by
  cases s with
  | false => exact h
  | true => change (-x)%M=(-y)%M; simp only [Int.neg_emod,Int.dvd_iff_emod_eq_zero,h]

theorem signed_principal_product (a : Int) (m x : Nat) (s c : Bool) :
    (signedValue s (1+4*(x:Int))*signedValue (c ^^ s)
      (1+4*(partnerNat a m x:Int)))%modTwo (m+2)=signedTarget a c%modTwo (m+2) := by
  rw [signedValue_mul]
  have hs : (s ^^ (c ^^ s))=c := by cases s <;> cases c <;> decide
  rw [hs]
  apply signedValue_mod_congr
  apply principal_product_congr
  rw [partnerNat_cast]
  exact principal_compatible a x m

theorem oddPartner_eq_of_product (N : Int) (m : Nat) (u v : Cube (m+1))
    (h : ((oddEncode m u:Int)*(oddEncode m v:Int))%modTwo (m+2)=N%modTwo (m+2)) :
    oddPartner N m u=v := by
  have hh:=(oddPartnerNat_iff N m u (oddEncode m v)).mp h
  have hb:=(oddEncode_bound m v)
  have hp : ((2^(m+2):Nat):Int)=modTwo (m+2) := by simp [modTwo]
  have hr : (oddEncode m v:Int)%modTwo (m+2)=(oddEncode m v:Int) := by
    rw [← hp]
    apply Int.emod_eq_of_lt <;> omega
  rw [hr] at hh
  have he : oddEncode m v=oddPartnerNat N m u := by omega
  unfold oddPartner
  rw [← he,oddDecode_oddEncode]


/-- The signed integer normalization avoids any small-width representative ambiguity. -/
def targetSign (N : Int) : Bool := decide (N%4=3)
def targetParameter (N : Int) : Int := (signedValue (targetSign N) N-1)/4

theorem target_normalization (N : Int) (hN : N%2=1) :
    signedTarget (targetParameter N) (targetSign N)=N := by
  by_cases h : N%4=3 <;> simp [signedTarget,targetParameter,targetSign,signedValue,h] <;> omega

theorem target_class_even (N : Int) (h : N%8=1 ∨ N%8=7) :
    targetParameter N%2=0 := by
  by_cases hs : N%4=3 <;> simp [targetParameter,targetSign,signedValue,hs] <;> omega

theorem target_class_one (N : Int) (h : N%16=5 ∨ N%16=11) :
    targetParameter N%4=1 := by
  by_cases hs : N%4=3 <;> simp [targetParameter,targetSign,signedValue,hs] <;> omega

theorem target_class_three (N : Int) (h : N%16=3 ∨ N%16=13) :
    targetParameter N%4=3 := by
  by_cases hs : N%4=3 <;> simp [targetParameter,targetSign,signedValue,hs] <;> omega

#print axioms oddPartnerNat_iff
#print axioms oddPartner_eq_of_product
#print axioms target_normalization
#print axioms target_class_even
#print axioms target_class_one
#print axioms target_class_three

theorem encode_cubeNot_add (m : Nat) (v : Cube m) :
    (encode m (cubeNot m v):Int)+(encode m v:Int)=(2:Int)^m-1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rcases v with ⟨v,t⟩
    have h:=ih v
    cases t <;> simp [cubeNot,encode,Int.natCast_add,Int.natCast_pow,Int.pow_succ] <;> omega

theorem oddEncode_shear_signed (m : Nat) (v : Cube m) (s : Bool) :
    (oddEncode m (shear m (v,s)):Int)%modTwo (m+2)=
      signedValue s (1+4*(encode m v:Int))%modTwo (m+2) := by
  cases s with
  | false => simp [oddEncode,shear,signedValue,Int.natCast_add,Int.natCast_mul]
  | true =>
    have h:=encode_cubeNot_add m v
    have hp : modTwo (m+2)=4*(2:Int)^m := by simp only [modTwo,Int.pow_add]; grind
    have he : (oddEncode m (shear m (v,true)):Int)=
        modTwo (m+2)-(1+4*(encode m v:Int)) := by
      simp only [oddEncode,shear,ite_true,Int.natCast_add,Int.natCast_mul,Int.cast_ofNat_Int]
      rw [hp]
      omega
    rw [he]
    simp [signedValue,Int.sub_eq_add_neg]

#print axioms oddEncode_shear_signed

/-- The conjugacy is proved by the actual modular multiplication equation and uniqueness. -/
theorem oddPartner_shear_coordinates (a : Int) (m : Nat) (v : Cube m) (s c : Bool) :
    oddPartner (signedTarget a c) m (shear m (v,s))=
      shear m (cubePartner a m v,c ^^ s) := by
  apply oddPartner_eq_of_product
  rw [Int.mul_emod,oddEncode_shear_signed,oddEncode_shear_signed,encode_cubePartner,
    ← Int.mul_emod]
  exact signed_principal_product a m (encode m v) s c

theorem oddPartner_conjugacy_pair (a : Int) (c : Bool) (m : Nat) (w : Cube (m+1)) :
    oddPartner (signedTarget a c) m w=
      shear m (cubePartner a m (shear m w).1,c ^^ (shear m w).2) := by
  have h:=oddPartner_shear_coordinates a m (shear m w).1 (shear m w).2 c
  change oddPartner (signedTarget a c) m (shear m (shear m w))=_ at h
  rw [shear_involutive] at h
  exact h

theorem oddPartner_normalized (N : Int) (hN : N%2=1) (m : Nat) (w : Cube (m+1)) :
    oddPartner N m w=
      shear m (cubePartner (targetParameter N) m (shear m w).1,
        targetSign N ^^ (shear m w).2) := by
  have h:=oddPartner_conjugacy_pair (targetParameter N) (targetSign N) m w
  simpa only [target_normalization N hN] using h

#print axioms oddPartner_conjugacy_pair
#print axioms oddPartner_normalized

theorem oddPartnerNat_reduced (N : Int) (m : Nat) (w : Cube (m+1)) :
    (oddPartnerNat N m w:Int)%modTwo (m+2)=(oddPartnerNat N m w:Int) := by
  rw [oddPartnerNat_cast,Int.emod_emod]

theorem oddPartnerNat_product (N : Int) (m : Nat) (w : Cube (m+1)) :
    ((oddEncode m w:Int)*(oddPartnerNat N m w:Int))%modTwo (m+2)=N%modTwo (m+2) :=
  (oddPartnerNat_iff N m w _).mpr (oddPartnerNat_reduced N m w)

theorem oddPartnerNat_odd (N : Int) (hN : N%2=1) (m : Nat) (w : Cube (m+1)) :
    oddPartnerNat N m w%2=1 := by
  have h:=congrArg (fun z : Int => z%modTwo 1) (oddPartnerNat_product N m w)
  rw [reduce_modTwo _ 1 (m+2) (by omega),reduce_modTwo _ 1 (m+2) (by omega)] at h
  change ((oddEncode m w:Int)*(oddPartnerNat N m w:Int))%2=N%2 at h
  have ho : (oddEncode m w:Int)%2=1 := by
    have hn:=oddEncode_odd m w
    omega
  rw [Int.mul_emod,ho,hN] at h
  simp only [Int.one_mul,Int.emod_emod] at h
  omega

theorem oddPartner_value (N : Int) (hN : N%2=1) (m : Nat) (w : Cube (m+1)) :
    oddEncode m (oddPartner N m w)=oddPartnerNat N m w := by
  exact oddEncode_oddDecode m (oddPartnerNat N m w)
    (oddPartnerNat_odd N hN m w) (oddPartnerNat_bound N m w)

theorem oddPartner_product (N : Int) (hN : N%2=1) (m : Nat) (w : Cube (m+1)) :
    ((oddEncode m w:Int)*(oddEncode m (oddPartner N m w):Int))%modTwo (m+2)=N%modTwo (m+2) := by
  rw [oddPartner_value N hN]
  exact oddPartnerNat_product N m w

#print axioms oddPartner_value
#print axioms oddPartner_product
end ReverseRoutes.DegreeBridge
