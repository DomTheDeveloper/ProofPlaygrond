import FactoringLean.Local
import Mathlib.RingTheory.Coprime.Lemmas

namespace FactoringLean.Alignment

/-- Encode the normalized square root with the existing Pascal fixed-point decoder. -/
def rootBase (D : ℤ) (j : ℕ) : ℤ := 1+4*Row.decode ((D-1)/8) 0 j

private theorem normalized {D z : ℤ} (j : ℕ) (hz : z%4=1)
    (he : z^2 ≡ D [ZMOD (2:ℤ)^(j+3)]) :
    D%8=1 ∧ z ≡ rootBase D j [ZMOD (2:ℤ)^(j+2)] := by
  let a := z/4
  have ha : z=1+4*a := by dsimp [a]; omega
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp he
  rw [ha,pow_add] at hv
  let b := 2*a^2+a+(2:ℤ)^j*v
  have hb : D=1+8*b := by dsimp [b]; nlinarith only [hv]
  have hd : (D-1)/8=b := by omega
  have hroot : (2:ℤ)^j ∣ 2*a^2+(1-(0:ℤ))*a-b := ⟨-v,by dsimp [b]; ring⟩
  have hbase := Local.guessed_root b 0 ⟨0,rfl⟩ j
  have hcmp := Row.residue_unique (W:=0) (N:=b) (x:=a) (y:=Row.decode b 0 j)
    ⟨0,rfl⟩ j hroot hbase
  obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp hcmp
  refine ⟨by omega,Int.modEq_iff_dvd.mpr ⟨t,?_⟩⟩
  unfold rootBase
  rw [hd,ha,pow_add]
  nlinarith only [ht]

theorem root_classes {D z : ℤ} (j : ℕ) (hz : Odd z)
    (he : z^2 ≡ D [ZMOD (2:ℤ)^(j+3)]) :
    D%8=1 ∧ (z ≡ rootBase D j [ZMOD (2:ℤ)^(j+2)] ∨
      z ≡ -rootBase D j [ZMOD (2:ℤ)^(j+2)]) := by
  obtain ⟨a,ha⟩ := hz
  by_cases hh : z%4=1
  · obtain ⟨hd,hr⟩ := normalized j hh he
    exact ⟨hd,Or.inl hr⟩
  · have hf : (-z)%4=1 := by omega
    obtain ⟨hd,hr⟩ := normalized (D:=D) j hf (by simpa using he)
    exact ⟨hd,Or.inr (by simpa using hr.neg)⟩

def candidates (N u v h : ℤ) (j : ℕ) : List ℤ :=
  let D := h^2+u*v*N
  let M := (2:ℤ)^(j+2)
  let i := Int.gcdA u M
  let r := rootBase D j
  if D%8=1 then [((h+r)*i)%M, ((h-r)*i)%M] else []

theorem candidate_count (N u v h : ℤ) (j : ℕ) : (candidates N u v h j).length≤2 := by
  by_cases he : (h^2+u*v*N)%8=1 <;> simp [candidates,he]

/-- Public list for a modular linear relation. No ordinary closeness is assumed. -/
theorem contains_factor (p q u v h : ℤ) (j : ℕ) (hp : Odd p) (hu : Odd u) (hh : Even h)
    (hrel : u*p-v*q ≡ 2*h [ZMOD (2:ℤ)^(j+3)]) :
    p%((2:ℤ)^(j+2)) ∈ candidates (p*q) u v h j := by
  let M := (2:ℤ)^(j+2)
  let D := h^2+u*v*(p*q)
  have hz : Odd (u*p-h) := (hu.mul hp).sub_even hh
  have hs : (u*p-h)^2 ≡ D [ZMOD (2:ℤ)^(j+3)] := by
    obtain ⟨a,ha⟩ := Int.modEq_iff_dvd.mp hrel
    apply Int.modEq_iff_dvd.mpr
    refine ⟨u*p*a,?_⟩
    calc D-(u*p-h)^2 = u*p*(2*h-(u*p-v*q)) := by dsimp [D]; ring
         _ = _ := by rw [ha]; ring
  obtain ⟨hD,hr⟩ := root_classes j hz hs
  have hunit : IsCoprime u (2:ℤ) := by obtain ⟨b,hb⟩ := hu; exact ⟨1,-b,by rw [hb]; ring⟩
  have hc : IsCoprime u M := hunit.pow_right
  have hg := Int.isCoprime_iff_gcd_eq_one.mp hc
  have hgcd := Int.gcd_eq_gcd_ab u M
  rw [hg] at hgcd
  have hinv : u*Int.gcdA u M ≡ 1 [ZMOD M] := Int.modEq_iff_dvd.mpr
    ⟨Int.gcdB u M,by push_cast at hgcd; omega⟩
  have convertRoot (r : ℤ) (hr : u*p-h ≡ r [ZMOD M]) :
      p ≡ (h+r)*Int.gcdA u M [ZMOD M] := by
    have h1 : u*p ≡ h+r [ZMOD M] := by simpa using hr.add_left h
    have h2 := h1.mul_right (Int.gcdA u M)
    have h3 := hinv.mul_left p
    calc p ≡ p*(u*Int.gcdA u M) [ZMOD M] := by simpa using h3.symm
         _ ≡ _ [ZMOD M] := by simpa only [mul_comm u p,mul_assoc] using h2
  change p%M ∈ (if D%8=1 then [((h+rootBase D j)*Int.gcdA u M)%M,
    ((h-rootBase D j)*Int.gcdA u M)%M] else [])
  rw [ite_eq_left hD]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rcases hr with h|h
  · exact Or.inl (convertRoot _ h)
  · apply Or.inr
    rw [sub_eq_add_neg]
    exact convertRoot _ h

/-- The standard 8-dimensional monic linear Coppersmith lattice satisfies its strict
short-vector margin with 5/8 of the bits of a k-bit divisor and k ≥ 39. -/
theorem lattice_margin {N X k b : ℕ} (hk : 39≤k) (hb : b≤k) (hbits : 5*k≤8*b)
    (hn : N≤2^(2*k)) (hx : X≤2^(k-b)) :
    2^26*N^10*X^28 < (2^(k-1))^32 := by
  calc 2^26*N^10*X^28 ≤ 2^26*(2^(2*k))^10*(2^(k-b))^28 :=
         Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)) (Nat.pow_le_pow_left hx _)
       _ < _ := by
         simp only [←pow_mul,←pow_add]
         exact Nat.pow_lt_pow_right (by decide) (by omega)

end FactoringLean.Alignment
