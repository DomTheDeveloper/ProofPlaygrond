import FactoringLean.Alignment
import Mathlib.Data.Nat.Sqrt

namespace FactoringLean.Trace

/-- With a zero modular offset, squaring the half-difference doubles its precision. -/
theorem doubled {a b : ℤ} (j : ℕ) (ha : Odd a) (hc : a≡b [ZMOD (2:ℤ)^(j+3)]) :
    let t := (a+b)/2
    2*t=a+b ∧ Odd t ∧ t^2 ≡ a*b [ZMOD (2:ℤ)^(2*j+4)] := by
  obtain ⟨m,hm⟩ := Int.modEq_iff_dvd.mp hc
  rw [pow_add] at hm
  let z := (2:ℤ)^j*m
  have hb : b=a+8*z := by dsimp [z]; nlinarith only [hm]
  have ht : (a+b)/2=a+4*z := by omega
  dsimp only
  rw [ht]
  refine ⟨by omega,?_,Int.modEq_iff_dvd.mpr ⟨-m^2,?_⟩⟩
  · obtain ⟨k,hk⟩ := ha
    exact ⟨k+2*z,by omega⟩
  · rw [hb,pow_add,Nat.mul_comm 2 j,pow_mul]
    dsimp [z]; ring

def lifts (M limit r : ℕ) : List ℕ :=
  (List.range (limit/M+1)).map (fun i : ℕ => r+M*i)

private theorem mem_lifts (M limit t : ℕ) (ht : t≤limit) : t ∈ lifts M limit (t%M) := by
  apply List.mem_map.mpr
  refine ⟨t/M,List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ht)),Nat.mod_add_div ..⟩

def centers (D : ℤ) (j limit : ℕ) : List ℕ :=
  let M := (2:ℕ)^(2*j+3)
  let r := Alignment.rootBase D (2*j+1)
  lifts M limit (r%(M:ℤ)).toNat ++ lifts M limit ((-r)%(M:ℤ)).toNat

theorem centers_count (D : ℤ) (j limit : ℕ) :
    (centers D j limit).length=2*(limit/2^(2*j+3)+1) := by simp [centers,lifts,two_mul]

theorem covers_center {a b : ℕ} (j limit : ℕ) (ha : Odd (a:ℤ))
    (hc : (a:ℤ)≡b [ZMOD (2:ℤ)^(j+3)]) (hlim : (a+b)/2≤limit) :
    (a+b)/2 ∈ centers (a*b:ℤ) j limit := by
  obtain ⟨_,ho,hs⟩ := doubled j ha hc
  have hs' : (((a:ℤ)+b)/2)^2 ≡ (a*b:ℤ) [ZMOD (2:ℤ)^((2*j+1)+3)] := by
    simpa only [show 2*j+1+3=2*j+4 by omega] using hs
  obtain ⟨_,hf⟩ := Alignment.root_classes (2*j+1) ho hs'
  let M := (2:ℕ)^(2*j+3)
  have ht : (((a:ℤ)+b)/2)=(((a+b)/2:ℕ):ℤ) := by push_cast; rfl
  have hM : (2:ℤ)^(2*j+1+2)=(M:ℤ) := by dsimp [M]
  rw [ht,hM] at hf
  have fn (r : ℤ) (h : (((a+b)/2:ℕ):ℤ) ≡ r [ZMOD (M:ℤ)]) :
      (a+b)/2 ∈ lifts M limit (r%(M:ℤ)).toNat := by
    change (((a+b)/2:ℕ):ℤ)%(M:ℤ)=r%(M:ℤ) at h
    rw [←h,←Int.natCast_mod,Int.toNat_natCast]
    exact mem_lifts M limit _ hlim
  exact List.mem_append.mpr (hf.imp (fn _) (fn _))

private theorem root_order {a b t : ℕ} (hb : b≤a) (ht : 2*t=a+b) :
    let z := (t^2-a*b).sqrt
    t+z=a ∧ t-z=b := by
  have hbt : b≤t := by omega
  have hsq : t^2=a*b+(t-b)^2 := by
    zify [hbt] at ht ⊢
    nlinarith only [ht,congrArg (fun v : ℤ => v*(b:ℤ)) ht]
  have hh : t^2-a*b=(t-b)^2 := by omega
  rw [hh,Nat.sqrt_eq']
  omega

def proposals (N u v j limit : ℕ) : List ℕ :=
  (centers ((u:ℤ)*v*N) j limit).flatMap fun t =>
    let z := (t^2-u*v*N).sqrt
    [(t+z)/u,(t-z)/u]

def factors (N u v j limit : ℕ) := (proposals N u v j limit).filter fun d => 1<d && d<N && N%d==0

theorem sound {N u v j limit d : ℕ} (h : d∈factors N u v j limit) : 1<d ∧ d<N ∧ d∣N := by
  have hh := (List.mem_filter.mp h).2
  simpa [Bool.and_eq_true,Nat.dvd_iff_mod_eq_zero,and_assoc] using hh

theorem covers_factor {p q u v : ℕ} (j limit : ℕ) (hp : 1<p) (hq : 1<q) (hu : 0<u)
    (ho : Odd ((u*p:ℕ):ℤ)) (hc : ((u*p:ℕ):ℤ) ≡ (v*q:ℕ) [ZMOD (2:ℤ)^(j+3)])
    (hlim : (u*p+v*q)/2 ≤ limit) : p ∈ factors (p*q) u v j limit := by
  let a := u*p
  let b := v*q
  let t := (a+b)/2
  have hc' := covers_center j limit ho hc hlim
  have htZ := (doubled j ho hc).1
  have ht : 2*t=a+b := by exact_mod_cast htZ
  have han : a*b = u*v*(p*q) := by dsimp [a,b]; ring
  have haz : ((a:ℤ)*b) = (u:ℤ)*v*(p*q:ℕ) := by exact_mod_cast han
  change t ∈ centers ((a:ℤ)*b) j limit at hc'
  rw [haz] at hc'
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨t,hc',?_⟩,?_⟩
  · change p ∈ [(t+(t^2-u*v*(p*q)).sqrt)/u,(t-(t^2-u*v*(p*q)).sqrt)/u]
    rw [←han]
    rcases le_total b a with h|h
    · have hh := (root_order h ht).1
      simp [hh,a,Nat.mul_div_cancel_left _ hu]
    · have ht' : 2*t=b+a := by omega
      have hh := (root_order h ht').2
      rw [Nat.mul_comm b a] at hh
      simp [hh,a,Nat.mul_div_cancel_left _ hu]
  · have hpN : p<p*q := by nlinarith [Nat.mul_le_mul_left p (show 2≤q by omega)]
    simp [hp,hpN,Nat.mod_eq_zero_of_dvd (dvd_mul_right p q)]

/-- Fixed public directions for the reproducible input-only search. -/
def slopes : List (ℕ×ℕ) := [(1,1),(3,5),(5,3),(3,7),(7,3)]

def totalCenters (k : ℕ) : ℕ :=
  (slopes.map fun (u,v) => 2*((u+v)*2^(k-1)/2^(2*(k/2-3)+3)+1)).sum

def searchAtWidth (N k : ℕ) : List ℕ :=
  slopes.flatMap fun (u,v) => factors N u v (k/2-3) ((u+v)*2^(k-1))

def search (N : ℕ) : List ℕ := searchAtWidth N ((N.log2+2)/2)

theorem center_budget : totalCenters 1024=314 := by decide +kernel

theorem search_sound {N d : ℕ} (hd : d∈search N) : 1<d ∧ d<N ∧ d∣N := by
  obtain ⟨⟨u,v⟩,_,hh⟩ := List.mem_flatMap.mp hd
  exact sound hh

end FactoringLean.Trace
