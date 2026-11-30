import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Residues of integers with a prescribed decimal length and digit sum

Proof and Lean formalization by @DomTheDeveloper. The fixed-modulus
construction of @i-kacba (Left to Solve note 595070) uses a nines-complement
block. Two adjacent widths give an explicit logarithmic margin here.
-/

namespace DecimalResidues

private abbrev value (w : List ℕ) : ℕ := Nat.ofDigits 10 w
private abbrev Valid (w : List ℕ) := ∀ a ∈ w, a < 10

private theorem fill (L t : ℕ) (h : t ≤ 9*L) :
    ∃ w : List ℕ, w.length = L ∧ w.sum = t ∧ Valid w := by
  induction L generalizing t with
  | zero =>
    refine ⟨[], rfl, ?_, fun _ h => False.elim (List.not_mem_nil h)⟩
    simp_all
  | succ L ih =>
    obtain ⟨w,hw,hs,hv⟩ := ih (t - min t 9) (by omega)
    refine ⟨min t 9 :: w, by simp [hw], by simp [hs], ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · omega
    · exact hv _ ha

/-- Each digit and its nines complement add to nine. -/
private theorem mirror (w : List ℕ) (vw : Valid w) :
    let c := w.map (9 - ·)
    c.sum + w.sum = 9*w.length ∧ value c + value w + 1 = 10^w.length := by
  induction w with
  | nil => simp [value]
  | cons a w ih =>
    have ha := vw a (by simp)
    obtain ⟨h1,h2⟩ := ih (fun z hz => vw z (by simp [hz]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, value,
      Nat.ofDigits_cons, pow_succ] at *
    constructor <;> omega

private theorem block (k u : ℕ) (hu : u < 10^k) :
    ∃ w : List ℕ, w.length = 2*k ∧ w.sum = 9*k ∧ Valid w ∧
      (value w : ℤ) = ((u : ℤ)+1)*(10^k-1) := by
  let l := Nat.digitsAppend 10 k u
  have hl : l.length = k := Nat.length_digitsAppend (by decide) k hu
  have vl : Valid l := Nat.lt_of_mem_digitsAppend (by decide) k
  have val : value l = u := by
    simp [l, value, Nat.digitsAppend, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]
  obtain ⟨s,e⟩ := mirror l vl
  let c := l.map (9 - ·)
  have hc : c.length = k := by simp [c,hl]
  have vc : Valid c := by
    intro a ha
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha
    omega
  refine ⟨c ++ l, by simp [hc,hl]; omega, ?_, ?_, ?_⟩
  · simpa [c,hl] using s
  · intro a ha
    exact (List.mem_append.mp ha).elim (vc _) (vl _)
  · change value c + value l + 1 = 10^l.length at e
    rw [hl,val] at e
    have ez := congrArg (fun n : ℕ => (n : ℤ)) e
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] at ez
    simp only [value,Nat.ofDigits_append,hc,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    change (_ + _ * (value l : ℤ)) = _
    rw [val]
    linarith

/-- The two block increments generate precisely the multiples of gcd(9,M). -/
private theorem span (M k : ℕ) (hM : 0<M) (base x : ℕ)
    (compat : base ≡ x [MOD Nat.gcd 9 M]) :
    ∃ u < M, ∃ w < M, (base : ℤ) + (10^k-1)*u +
      (10^k)^2*(10*10^k-1)*w ≡ x [ZMOD (M : ℤ)] := by
  have cm : (base : ℤ) ≡ x [ZMOD (Nat.gcd 9 M : ℕ)] := by exact_mod_cast compat
  obtain ⟨q,hq⟩ := Int.modEq_iff_dvd.mp cm
  have bez := Nat.gcd_eq_gcd_ab 9 M
  let z := (9 : ℕ).gcdA M * q
  let T : ℤ := 10^k
  let a := -(10*T^2+9*T+9)*z
  have algebra : (T-1)*a + T^2*(10*T-1)*z = 9*z := by dsimp [a]; ring
  have mb : (base : ℤ) + 9*z ≡ x [ZMOD (M : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨(9 : ℕ).gcdB M * q, ?_⟩
    dsimp [z]
    push_cast at bez
    linear_combination hq + q * bez
  let small (v : ℤ) := (v % M).toNat
  have pos : (0 : ℤ) < M := by exact_mod_cast hM
  have eqc (v : ℤ) : (small v : ℤ) = v % M := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have ltM (v : ℤ) : small v < M := by
    have : (small v : ℤ) < M := by rw [eqc]; exact Int.emod_lt_of_pos _ pos
    exact_mod_cast this
  have mc (v : ℤ) : (small v : ℤ) ≡ v [ZMOD (M : ℤ)] := by
    rw [eqc]; exact Int.mod_modEq _ _
  refine ⟨_,ltM a,_,ltM z, ?_⟩
  change (base : ℤ) + (T-1)*(small a : ℤ) + T^2*(10*T-1)*(small z : ℤ) ≡ _ [ZMOD _]
  apply Int.ModEq.trans ((Int.ModEq.rfl.add (Int.ModEq.rfl.mul (mc a))).add (Int.ModEq.rfl.mul (mc z)))
  rwa [add_assoc,algebra]

/-- With a logarithmic margin at both ends of the digit-sum range, the
digital-root congruence is the only restriction on the residue. -/
theorem classification {M k d s x : ℕ} (positive : 0 < M) (fits : M ≤ 10^k)
    (lo : 9*(2*k+1)+1 ≤ s) (hi : s+9*(2*k+1) ≤ 9*d) :
    (∃ y, (Nat.digits 10 y).length = d ∧ (Nat.digits 10 y).sum = s ∧ y ≡ x [MOD M])
      ↔ s ≡ x [MOD Nat.gcd 9 M] := by
  have digitRule (n : ℕ) := (Nat.modEq_digits_sum 9 10 (by decide) n).of_dvd (Nat.gcd_dvd_left 9 M)
  constructor
  · rintro ⟨y,_,hs,hm⟩
    rw [← hs]
    exact (digitRule y).symm.trans (hm.of_dvd (Nat.gcd_dvd_right 9 M))
  intro hx
  let L := d - (4*k+2)
  let t := s - 9*(2*k+1)
  let a := min 9 t
  obtain ⟨p,hp,sp,vp⟩ := fill (L-1) (t-a) (by dsimp [a,t,L]; omega)
  let P := p ++ [a]
  have pa : a < 10 := by dsimp [a]; omega
  have nz : a ≠ 0 := by dsimp [a,t]; omega
  let T : ℤ := 10^k
  let C := (T-1) + T^2*(10*T-1) + (10 : ℤ)^(4*k+2)*(value P : ℤ)
  have make (u w : ℕ) (hu : u < M) (hw : w < M) :
      ∃ y : ℕ, (Nat.digits 10 y).length = d ∧ (Nat.digits 10 y).sum = s ∧
        (y : ℤ) = C + (T-1)*u + T^2*(10*T-1)*w := by
    obtain ⟨b,lb,sb,vb,eb⟩ := block k u (by omega)
    have fits' : M ≤ 10^(k+1) := fits.trans (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨c,lc,sc,vc,ec⟩ := block (k+1) w (by omega)
    let digits := (b ++ c) ++ P
    have good : Valid digits := by
      intro v hv
      simp only [digits,P,List.mem_append,List.mem_singleton] at hv
      rcases hv with (h|h)|(h|rfl)
      · exact vb _ h
      · exact vc _ h
      · exact vp _ h
      · exact pa
    have rd : Nat.digits 10 (value digits) = digits := by
      apply Nat.digits_ofDigits _ (by decide) _ good
      intro _
      simpa [digits,P] using nz
    refine ⟨value digits,?_,?_,?_⟩
    · rw [rd]; simp [digits,P,lb,lc,hp,L]; omega
    · rw [rd]; simp [digits,P,sb,sc,sp,a,t]; omega
    · simp only [digits,value,Nat.ofDigits_append,List.length_append,lb,lc,
        Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      change ((value b : ℤ) + 10^(2*k)*(value c : ℤ)) + _ = _
      rw [eb,ec,show 2*k+2*(k+1)=4*k+2 by omega,show 2*k=k*2 by omega,pow_mul,pow_succ]
      dsimp [C,T]
      ring
  obtain ⟨B,_,sumB,eqB⟩ := make 0 0 positive positive
  simp only [Nat.cast_zero,mul_zero,add_zero] at eqB
  have bh := digitRule B
  rw [sumB] at bh
  obtain ⟨u,hu,w,hw,h⟩ := span M k positive B x (bh.trans hx)
  obtain ⟨y,ly,sy,ey⟩ := make u w hu hw
  refine ⟨y,ly,sy,?_⟩
  have hm : (y : ℤ) ≡ x [ZMOD (M : ℤ)] := by rwa [ey,← eqB]
  exact_mod_cast hm

#print axioms classification
end DecimalResidues
