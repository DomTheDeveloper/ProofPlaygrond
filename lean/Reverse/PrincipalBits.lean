import Reverse.PrincipalPartner
import Reverse.DegreeStructure
/-! Actual modular partner bits and their ANF recurrence.
    By Dom the Developer. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace ReverseRoutes.DegreeBridge
open ReverseRoutes.Principal
open ReverseRoutes.Degree

def partnerNat (a : Int) (m x : Nat) : Nat := (principal a m x).toNat

theorem partnerNat_cast (a : Int) (m x : Nat) :
    (partnerNat a m x : Int)=principal a m x :=
  Int.toNat_of_nonneg (principal_bounds a x m).1

theorem partnerNat_bound (a : Int) (m x : Nat) : partnerNat a m x < 2^m := by
  have h := (principal_bounds a x m).2
  rw [← partnerNat_cast] at h
  change (partnerNat a m x : Int)<(2:Int)^m at h
  have hpow : ((2^m:Nat):Int)=(2:Int)^m := by simp
  rw [← hpow] at h
  omega

theorem partnerNat_prefix (a : Int) (x j k : Nat) (hjk : j≤k) :
    partnerNat a k x % 2^j=partnerNat a j x := by
  have h := congrArg Int.toNat (principal_prefix a x j k hjk)
  have hp : 0<modTwo j := Int.pow_pos (by decide)
  rw [Int.toNat_emod (principal_bounds a x k).1 (by omega)] at h
  have hpow : ((2^j:Nat):Int)=modTwo j := by simp [modTwo]
  rw [← hpow,Int.toNat_natCast] at h
  exact h

theorem partnerNat_half (a : Int) (n x : Nat) :
    partnerNat a (n+1) (x+2^n)=(partnerNat a (n+1) x+2^n)%2^(n+1) := by
  apply Int.ofNat_inj.mp
  simp only [partnerNat_cast,Int.natCast_emod,Int.natCast_add,Int.natCast_pow,Int.cast_ofNat_Int]
  simpa only [Nat.add_sub_cancel,modTwo] using
    principal_half_translation a (x:Int) (n+1) (by omega)

theorem partnerNat_quarter (a : Int) (n x : Nat) :
    partnerNat a (n+2) (x+2^n)=(partnerNat a (n+2) x+3*2^n)%2^(n+2) := by
  apply Int.ofNat_inj.mp
  simp only [partnerNat_cast,Int.natCast_emod,Int.natCast_add,Int.natCast_mul,Int.natCast_pow,Int.cast_ofNat_Int]
  have hq := principal_quarter_translation a (x:Int) (n+2) (by omega)
  simp only [Nat.add_sub_cancel] at hq
  rw [hq]
  have hm : modTwo (n+2)=4*(2:Int)^n := by
    simp only [modTwo,Int.pow_add]; grind
  have he : principal a (n+2) (x:Int)-(2:Int)^n =
      principal a (n+2) (x:Int)+3*(2:Int)^n-modTwo (n+2) := by rw [hm]; omega
  rw [he,Int.sub_emod_right]
  rfl


theorem parity_borrow (q : Nat) :
    decide ((q+3)/2%2=1) = (decide (q/2%2=1) ^^ !decide (q%2=1)) := by
  by_cases h0 : q%2=1 <;> by_cases h1 : q/2%2=1 <;> simp [h0,h1] <;> omega

theorem bit_add_three_place (n y : Nat) :
    (y+3*2^n).testBit (n+1) = (y.testBit (n+1) ^^ !(y.testBit n)) := by
  simp only [Nat.testBit_eq_decide_div_mod_eq,Nat.pow_succ,
    ← Nat.div_div_eq_div_mul,Nat.add_mul_div_right _ _ (Nat.two_pow_pos n)]
  exact parity_borrow (y/2^n)

theorem bit_add_place (n y : Nat) :
    (y+2^n).testBit n = !(y.testBit n) := by
  simp only [Nat.testBit_eq_decide_div_mod_eq,Nat.add_div_right _ (Nat.two_pow_pos n)]
  by_cases h : y/2^n%2=1 <;> simp [h] <;> omega

def encode : (n : Nat) → Cube n → Nat
  | 0, _ => 0
  | n+1, (v,t) => encode n v + if t then 2^n else 0

def topBit (a : Int) (n : Nat) (v : Cube n) : Bool :=
  (partnerNat a (n+1) (encode n v)).testBit n

def remainder (a : Int) (n : Nat) (v : Cube n) : Bool :=
  (partnerNat a (n+2) (encode n v)).testBit (n+1)

theorem actual_top_recurrence (a : Int) (n : Nat) (v : Cube n) (t : Bool) :
    topBit a (n+1) (v,t) = (remainder a n v ^^ (t && !(topBit a n v))) := by
  cases t with
  | false => simp [topBit,remainder,encode]
  | true =>
    simp only [topBit,remainder,encode,ite_true,Bool.true_and]
    rw [partnerNat_quarter,Nat.testBit_mod_two_pow]
    simp only [show decide (n+1<n+2)=true by simp,Bool.true_and]
    rw [bit_add_three_place]
    have h := congrArg (fun z => z.testBit n)
      (partnerNat_prefix a (encode n v) (n+1) (n+2) (by omega))
    rw [Nat.testBit_mod_two_pow] at h
    simp only [show decide (n<n+1)=true by simp,Bool.true_and] at h
    rw [h]

/-- The recurrence is for the ANF of the actual modular partner's bits. -/
theorem actual_anf_recurrence (a : Int) (n : Nat) :
    anf (n+1) (topBit a (n+1)) =
      .split (anf n (remainder a n)) (complement (anf n (topBit a n))) := by
  have hf : topBit a (n+1) =
      fun x => remainder a n x.1 ^^ (x.2 && !(topBit a n x.1)) := by
    funext x; exact actual_top_recurrence a n x.1 x.2
  rw [hf]
  have hh := anf_shannon (remainder a n) (fun v => !(topBit a n v))
  simpa only [anf_complement] using hh


def decode : (n : Nat) → Nat → Cube n
  | 0, _ => ()
  | n+1, x => (decode n x,x.testBit n)

theorem encode_bound (n : Nat) (v : Cube n) : encode n v<2^n := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    rcases v with ⟨v,t⟩
    have h:=ih v
    cases t <;> simp [encode,Nat.pow_succ] <;> omega

theorem encode_decode (n x : Nat) : encode n (decode n x)=x%2^n := by
  induction n with
  | zero => simp [encode,Nat.mod_one]
  | succ n ih =>
    simp only [encode,decode,ih,Nat.pow_succ,Nat.mod_mul,Nat.testBit_eq_decide_div_mod_eq]
    by_cases h : x/2^n%2=1
    · simp [h]
    · have hz : x/2^n%2=0 := by omega
      simp [hz]

theorem encode_injective (n : Nat) (u v : Cube n) (h : encode n u=encode n v) : u=v := by
  induction n with
  | zero => cases u; cases v; rfl
  | succ n ih =>
    rcases u with ⟨u,s⟩
    rcases v with ⟨v,t⟩
    have hu:=encode_bound n u
    have hv:=encode_bound n v
    cases s <;> cases t <;> simp [encode] at h
    · exact congrArg (fun w => (w,false)) (ih u v h)
    · omega
    · omega
    · have he : encode n u=encode n v := by omega
      exact congrArg (fun w => (w,true)) (ih u v he)

theorem decode_encode (n : Nat) (v : Cube n) : decode n (encode n v)=v := by
  apply encode_injective n
  rw [encode_decode,Nat.mod_eq_of_lt (encode_bound n v)]

theorem decode_congr (n x y : Nat) (h : x%2^n=y%2^n) : decode n x=decode n y := by
  apply encode_injective n
  simpa only [encode_decode] using h

theorem partnerNat_involution (a : Int) (n x : Nat) :
    partnerNat a n (partnerNat a n x)=x%2^n := by
  apply Int.ofNat_inj.mp
  simp only [partnerNat_cast,Int.natCast_emod,Int.natCast_pow,Int.cast_ofNat_Int]
  exact principal_involution a x n

theorem partnerNat_congr (a : Int) (n x y : Nat) (h : x%2^n=y%2^n) :
    partnerNat a n x=partnerNat a n y := by
  apply Int.ofNat_inj.mp
  simp only [partnerNat_cast]
  apply principal_congr_input
  have hh:=congrArg (fun z : Nat => (z:Int)) h
  simpa only [Int.natCast_emod,Int.natCast_pow,Int.cast_ofNat_Int,modTwo] using hh

def cubePartner (a : Int) (n : Nat) (v : Cube n) : Cube n :=
  decode n (partnerNat a n (encode n v))

theorem encode_cubePartner (a : Int) (n : Nat) (v : Cube n) :
    encode n (cubePartner a n v)=partnerNat a n (encode n v) := by
  rw [cubePartner,encode_decode,Nat.mod_eq_of_lt (partnerNat_bound a n _)]

theorem cubePartner_involution (a : Int) (n : Nat) (v : Cube n) :
    cubePartner a n (cubePartner a n v)=v := by
  apply encode_injective n
  rw [encode_cubePartner,encode_cubePartner,partnerNat_involution,
    Nat.mod_eq_of_lt (encode_bound n v)]

theorem cubePartner_no_fixed (a : Int) (n : Nat) (hn : 0<n) (ha : a%2=1) (v : Cube n) :
    cubePartner a n v≠v := by
  intro h
  have he:=congrArg (encode n) h
  rw [encode_cubePartner] at he
  have hh:=congrArg (fun z : Nat => (z:Int)) he
  rw [partnerNat_cast] at hh
  have hf:=odd_parameter_swaps_parity a (encode n v) n hn ha
  rw [hh] at hf
  exact hf rfl


theorem cubePartner_split (a : Int) (n : Nat) (v : Cube n) (t : Bool) :
    cubePartner a (n+1) (v,t) = (cubePartner a n v,t ^^ topBit a n v) := by
  change (decode n (partnerNat a (n+1) (encode (n+1) (v,t))),
    (partnerNat a (n+1) (encode (n+1) (v,t))).testBit n) =
      (cubePartner a n v,t ^^ topBit a n v)
  apply Prod.ext
  · change decode n (partnerNat a (n+1) (encode (n+1) (v,t))) =
      decode n (partnerNat a n (encode n v))
    apply decode_congr
    rw [partnerNat_prefix a _ n (n+1) (by omega),
      Nat.mod_eq_of_lt (partnerNat_bound a n _)]
    apply partnerNat_congr
    cases t <;> simp [encode]
  · cases t with
    | false => simp [encode,topBit]
    | true =>
      simp only [encode,ite_true]
      rw [partnerNat_half,Nat.testBit_mod_two_pow]
      simp only [show decide (n<n+1)=true by simp,Bool.true_and,bit_add_place]
      simp [topBit]

theorem actual_top_invariant (a : Int) (n : Nat) (v : Cube n) :
    topBit a n (cubePartner a n v)=topBit a n v := by
  have h:=congrArg (fun z : Cube n × Bool => z.2)
    (cubePartner_involution a (n+1) (v,false))
  rw [cubePartner_split,cubePartner_split] at h
  simp only [Bool.false_xor] at h
  cases h0 : topBit a n v <;> cases h1 : topBit a n (cubePartner a n v) <;> simp_all

theorem actual_remainder_invariant (a : Int) (n : Nat) (v : Cube n) :
    remainder a n (cubePartner a n v)=remainder a n v := by
  apply invariant_remainder (cubePartner a n) (topBit a n) (remainder a n)
    (actual_top_invariant a n)
  intro w t
  have h:=actual_top_invariant a (n+1) (w,t)
  rw [cubePartner_split,actual_top_recurrence,actual_top_recurrence] at h
  exact h

#print axioms actual_anf_recurrence
#print axioms cubePartner_involution
#print axioms cubePartner_no_fixed
#print axioms actual_remainder_invariant


theorem principal_parameter_congr (a b x : Int) (n : Nat)
    (hab : a%modTwo n=b%modTwo n) : principal a n x=principal b n x := by
  have h : Compatible b n x (principal a n x) := by
    unfold Compatible
    rw [← hab]
    exact principal_compatible a x n
  have he:=(compatible_iff_principal b x (principal a n x) n).mp h
  simpa only [principal_reduced] using he

theorem partnerNat_parameter_congr (a b : Int) (n x : Nat)
    (hab : a%modTwo n=b%modTwo n) : partnerNat a n x=partnerNat b n x := by
  exact congrArg Int.toNat (principal_parameter_congr a b x n hab)

theorem topBit_parameter_mod (a : Int) (n : Nat) :
    topBit a n=topBit (a%modTwo (n+1)) n := by
  funext v
  unfold topBit
  rw [partnerNat_parameter_congr a (a%modTwo (n+1)) (n+1) (encode n v) (by simp)]

theorem actual_even_base (a : Int) (ha : a%2=0) :
    rank (anf 1 (topBit a 1))=2 := by
  rw [topBit_parameter_mod a 1]
  change rank (anf 1 (topBit (a%4) 1))=2
  have hc : a%4=0 ∨ a%4=2 := by omega
  rcases hc with h|h <;> rw [h] <;> decide

theorem actual_one_mod_four_base (a : Int) (ha : a%4=1) :
    rank (anf 2 (topBit a 2))=2 := by
  rw [topBit_parameter_mod a 2]
  change rank (anf 2 (topBit (a%8) 2))=2
  have hc : a%8=1 ∨ a%8=5 := by omega
  rcases hc with h|h <;> rw [h] <;> decide

theorem actual_three_mod_four_constant (a : Int) (ha : a%4=3) :
    rank (anf 2 (topBit a 2))≤1 := by
  rw [topBit_parameter_mod a 2]
  change rank (anf 2 (topBit (a%8) 2))≤1
  have hc : a%8=3 ∨ a%8=7 := by omega
  rcases hc with h|h <;> rw [h] <;> decide

theorem actual_three_mod_four_base (a : Int) (ha : a%4=3) :
    rank (anf 3 (topBit a 3))=2 := by
  rw [topBit_parameter_mod a 3]
  change rank (anf 3 (topBit (a%16) 3))=2
  have hc : a%16=3 ∨ a%16=7 ∨ a%16=11 ∨ a%16=15 := by omega
  rcases hc with h|h|h|h <;> rw [h] <;> decide

#print axioms actual_even_base
#print axioms actual_one_mod_four_base
#print axioms actual_three_mod_four_constant
#print axioms actual_three_mod_four_base

end ReverseRoutes.DegreeBridge
