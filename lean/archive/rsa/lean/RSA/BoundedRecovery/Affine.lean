import Std

/-!
# Bounded affine row coverage

By Dom the Developer.

These are proofs of the mathematical finite row specification in the bounded
recovery paper. The executable certificate-producing Euclidean inverse is
included. No hypothesis assumes the sought modular row identity or existence
of an inverse for odd inputs. This is not a correspondence proof for Python.
-/

namespace RSA.BoundedRecovery.Affine

/-- Extended Euclid carries its exact integer Bezout certificate. -/
def bezout (a b : Nat) :
    {c : Int × Int // c.1*(a : Int) + c.2*(b : Int) = (a.gcd b : Int)} := by
  by_cases ha : a = 0
  · subst a
    exact ⟨(0,1), by simp⟩
  · obtain ⟨⟨x,y⟩,eq⟩ := bezout (b%a) a
    refine ⟨(y-x*(b/a : Nat),x), ?_⟩
    rw [Nat.gcd_rec a b]
    have splitNat := Nat.div_add_mod b a
    have splitInt : (a : Int)*(↑(b/a) : Int) + (↑(b%a) : Int) = b := by
      exact_mod_cast splitNat
    change x*(↑(b%a) : Int) + y*(a : Int) = _ at eq
    change (y-x*(↑(b/a) : Int))*(a : Int) + x*(b : Int) = _
    rw [← eq, ← splitInt]
    grind
termination_by a
decreasing_by exact Nat.mod_lt _ (by omega)

def inverse (a M : Nat) : Int := (bezout a M).val.1

theorem inverse_certificate (a M : Nat) (h : a.gcd M = 1) :
    ∃ w : Int, (a : Int)*inverse a M + (M : Int)*w = 1 := by
  refine ⟨(bezout a M).val.2, ?_⟩
  have hcert := (bezout a M).property
  have hg : (a.gcd M : Int)=1 := by exact_mod_cast h
  have hcert' := hcert.trans hg
  dsimp only [inverse]
  grind

theorem odd_coprime_power_two (a m : Nat) (ha : a%2=1) :
    a.gcd (2^m) = 1 := by
  apply Nat.gcd_pow_right_of_gcd_eq_one
  rw [Nat.gcd_comm a 2, Nat.gcd_rec, ha]
  simp

theorem odd_inverse_power_two (a m : Nat) (ha : a%2=1) :
    ∃ w : Int, (a : Int)*inverse a (2^m) + (2^m : Nat)*w = 1 :=
  inverse_certificate a (2^m) (odd_coprime_power_two a m ha)

/-- The ordinary product, not merely its modular reduction, fixes the carry. -/
theorem expanded_product_carry (N a b M u v : Int) (hM : 0 < M)
    (hprod : N = (a+M*u)*(b+M*v)) :
    (N-a*b)/M = a*v+b*u+M*u*v := by
  have heq : N-a*b = M*(a*v+b*u+M*u*v) := by grind
  rw [heq]
  simp [Int.ne_of_gt hM]

/-- Exactly one canonical high block satisfies the affine row congruence. -/
theorem canonical_row (a b M u v z w c : Int)
    (_hM : 0 < M) (hbez : a*z+M*w=1)
    (hc : c=a*v+b*u+M*u*v) (hv0 : 0 ≤ v) (hvM : v < M) :
    ((z*c)%M + ((-z*b)%M)*u)%M = v := by
  have hdiv : M ∣ (z*c+(-z*b)*u)-v := by
    refine ⟨z*u*v-w*v, ?_⟩
    grind
  calc
    ((z*c)%M + ((-z*b)%M)*u)%M = (z*c+(-z*b)*u)%M := by
      simp [Int.add_emod, Int.mul_emod]
    _ = v%M := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      (Int.emod_eq_zero_of_dvd hdiv)
    _ = v := Int.emod_eq_of_lt hv0 hvM

theorem canonical_row_unique (M A B u v₁ v₂ : Int)
    (hv₁ : 0 ≤ v₁ ∧ v₁ < M) (hv₂ : 0 ≤ v₂ ∧ v₂ < M)
    (h₁ : v₁%M = (A+B*u)%M) (h₂ : v₂%M = (A+B*u)%M) : v₁=v₂ := by
  rw [Int.emod_eq_of_lt hv₁.1 hv₁.2] at h₁
  rw [Int.emod_eq_of_lt hv₂.1 hv₂.2] at h₂
  omega

/-- Public interval arithmetic retains the true factors. `Q` can be floor sqrt N. -/
theorem public_factor_bounds (N p q ell h Q : Int)
    (hp0 : 0 < p) (hq0 : 0 < q) (hQ : 0 < Q)
    (hpell : ell ≤ p) (hqell : ell ≤ q) (hph : p ≤ h)
    (hqQ : q ≤ Q) (hprod : N=p*q) :
    ell ≤ q ∧ (N+h-1)/h ≤ q ∧ q ≤ Q ∧
      ell ≤ p ∧ (N+Q-1)/Q ≤ p ∧ p ≤ h := by
  have hh : 0 < h := by omega
  have hNqh : N ≤ q*h := by
    have := Int.mul_le_mul_of_nonneg_left hph (by omega : 0 ≤ q)
    grind
  have hNpQ : N ≤ p*Q := by
    have := Int.mul_le_mul_of_nonneg_left hqQ (by omega : 0 ≤ p)
    grind
  have hceilq : (N+h-1)/h ≤ q := by
    have hlt : N+h-1 < (q+1)*h := by grind
    have := (Int.ediv_lt_iff_lt_mul hh).mpr hlt
    omega
  have hceilp : (N+Q-1)/Q ≤ p := by
    have hlt : N+Q-1 < (p+1)*Q := by grind
    have := (Int.ediv_lt_iff_lt_mul hQ).mpr hlt
    omega
  exact ⟨hqell,hceilq,hqQ,hpell,hceilp,hph⟩

theorem smaller_public_bound (N p q ell h : Int)
    (hp0 : 0<p) (hq0 : 0<q) (hqell : ell≤q) (hph : p≤h)
    (hprod : N=p*q) : max ell ((N+h-1)/h)≤q := by
  have hh : 0<h := by omega
  have hN : N≤q*h := by
    have := Int.mul_le_mul_of_nonneg_left hph (by omega : 0≤q)
    grind
  have hc : (N+h-1)/h≤q := by
    have hlt : N+h-1<(q+1)*h := by grind
    have := (Int.ediv_lt_iff_lt_mul hh).mpr hlt
    omega
  exact Int.max_le.mpr ⟨hqell,hc⟩

/-- Each odd prefix has exactly M canonical rows. -/
def rows (M : Nat) : List (Nat × Nat) :=
  (List.range (M/2)).flatMap fun i =>
    (List.range M).map fun u => (2*i+1,u)

private theorem flatMap_const_length (xs : List Nat) (f : Nat → List α)
    (M : Nat) (h : ∀ x, (f x).length=M) : (xs.flatMap f).length=xs.length*M := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [h,ih,Nat.add_mul,Nat.add_comm]

theorem rows_length (M : Nat) : (rows M).length = (M/2)*M := by
  unfold rows
  rw [flatMap_const_length _ _ M (by intro x; simp)]
  simp

theorem rows_length_le_square (M : Nat) : (rows M).length ≤ M*M := by
  rw [rows_length]
  exact Nat.mul_le_mul_right M (Nat.div_le_self M 2)

theorem row_membership (M a u : Nat) (hM : M%2=0) (ha : a%2=1)
    (haM : a<M) (hu : u<M) : (a,u) ∈ rows M := by
  have hi : a/2 < M/2 := by omega
  have heq : 2*(a/2)+1=a := by omega
  apply List.mem_flatMap.mpr
  refine ⟨a/2, List.mem_range.mpr hi, ?_⟩
  apply List.mem_map.mpr
  exact ⟨u,List.mem_range.mpr hu,by simp [heq]⟩

/-- Every bounded odd q occurs in its unique residue/quotient row. -/
theorem odd_row_coverage (M q : Nat) (hM : 0 < M) (heven : M%2=0)
    (hodd : q%2=1) (hq : q<M*M) :
    (q%M,q/M) ∈ rows M ∧ q%M+M*(q/M)=q := by
  have htwo : 2 ∣ M := Nat.dvd_of_mod_eq_zero heven
  have hres : (q%M)%2=1 := by rw [Nat.mod_mod_of_dvd q htwo,hodd]
  refine ⟨row_membership M (q%M) (q/M) heven hres
    (Nat.mod_lt q hM) ((Nat.div_lt_iff_lt_mul hM).mpr hq), ?_⟩
  exact Nat.mod_add_div q M

/-- Both canonical blocks fit whenever the operand is below M squared. -/
theorem canonical_operand_blocks (M q : Nat) (hM : 0 < M) (hq : q<M*M) :
    q%M<M ∧ q/M<M ∧ q=q%M+M*(q/M) := by
  exact ⟨Nat.mod_lt q hM,(Nat.div_lt_iff_lt_mul hM).mpr hq,(Nat.mod_add_div q M).symm⟩

def lowBlock (N : Int) (M a : Nat) : Int := (N*inverse a M)%(M : Int)

def highBlock (N : Int) (M a u : Nat) : Int :=
  let z := inverse a M
  let b := lowBlock N M a
  let c := (N-(a : Int)*b)/(M : Int)
  ((z*c)%(M : Int)+((-z*b)%(M : Int))*(u : Int))%(M : Int)

def candidate (N : Int) (M a u : Nat) : Int × Int :=
  (lowBlock N M a+(M : Int)*highBlock N M a u,
   (a : Int)+(M : Int)*(u : Int))

def candidates (N : Int) (M : Nat) : List (Int × Int) :=
  (rows M).map fun (a,u) => candidate N M a u

def verified (N : Int) (M : Nat) (ql qh pl ph : Int) : List (Int × Int) :=
  (candidates N M).filter fun (p,q) =>
    decide (ql ≤ q ∧ q ≤ qh ∧ pl ≤ p ∧ p ≤ ph ∧ p*q=N)

theorem candidates_length (N : Int) (M : Nat) :
    (candidates N M).length = (M/2)*M := by simp [candidates,rows_length]

theorem verified_sound (N : Int) (M : Nat) (ql qh pl ph p q : Int)
    (hmem : (p,q) ∈ verified N M ql qh pl ph) :
    ql ≤ q ∧ q ≤ qh ∧ pl ≤ p ∧ p ≤ ph ∧ p*q=N := by
  simpa [verified,List.mem_filter] using (List.mem_filter.mp hmem).2

/-- The formula reconstructs the true larger operand, using the public inverse. -/
theorem candidate_reconstructs (N : Int) (M p q : Nat)
    (hM : 0 < M) (hp : p<M*M)
    (hunit : (q%M).gcd M=1) (hprod : (p : Int)*(q : Int)=N) :
    candidate N M (q%M) (q/M) = ((p : Int),(q : Int)) := by
  let a := q%M
  let u := q/M
  let b := p%M
  let v := p/M
  let z := inverse a M
  have hmi : 0 < (M : Int) := by exact_mod_cast hM
  obtain ⟨w,hw⟩ := inverse_certificate a M hunit
  change (a : Int)*z+(M : Int)*w=1 at hw
  have hsplitq : (q : Int)=(a : Int)+(M : Int)*(u : Int) := by
    exact_mod_cast (Nat.mod_add_div q M).symm
  have hsplitp : (p : Int)=(b : Int)+(M : Int)*(v : Int) := by
    exact_mod_cast (Nat.mod_add_div p M).symm
  have hdiv : (M : Int) ∣ N*z-(p : Int) := by
    refine ⟨(p : Int)*((u : Int)*z-w),?_⟩
    rw [←hprod,hsplitq]
    grind
  have hlow : lowBlock N M a=(b : Int) := by
    change (N*z)%(M : Int)=(b : Int)
    calc
      _ = (p : Int)%(M : Int) :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdiv)
      _ = _ := rfl
  have hv0 : (0 : Int) ≤ (v : Int) := Int.natCast_nonneg v
  have hvM : (v : Int)<(M : Int) := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hM).mpr hp
  have hcarry := expanded_product_carry N (a : Int) (b : Int) (M : Int)
    (u : Int) (v : Int) hmi (by rw [←hsplitp,←hsplitq]; grind)
  have hhigh : highBlock N M a u=(v : Int) := by
    unfold highBlock
    rw [hlow]
    exact canonical_row (a : Int) (b : Int) (M : Int) (u : Int) (v : Int)
      z w ((N-(a : Int)*(b : Int))/(M : Int)) hmi hw hcarry hv0 hvM
  change candidate N M a u=((p : Int),(q : Int))
  simp only [candidate,hlow,hhigh]
  rw [←hsplitp,←hsplitq]

theorem power_two_even (m : Nat) (hm : 0<m) : (2^m)%2=0 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  rw [hk,Nat.pow_succ]
  simp

/-- No inverse-existence hypothesis remains for odd operands modulo 2^m. -/
theorem candidates_complete (N : Int) (m p q : Nat)
    (hm : 0<m) (hodd : q%2=1)
    (hp : p<(2^m)*(2^m)) (hq : q<(2^m)*(2^m))
    (hprod : (p : Int)*(q : Int)=N) :
    ((p : Int),(q : Int)) ∈ candidates N (2^m) := by
  let M := 2^m
  have hM : 0<M := Nat.two_pow_pos m
  have heven : M%2=0 := power_two_even m hm
  have haodd : (q%M)%2=1 := by
    rw [Nat.mod_mod_of_dvd q (Nat.dvd_of_mod_eq_zero heven),hodd]
  have hunit : (q%M).gcd M=1 := odd_coprime_power_two (q%M) m haodd
  have hrow := (odd_row_coverage M q hM heven hodd hq).1
  have hvalue := candidate_reconstructs N M p q hM hp hunit hprod
  exact List.mem_map.mpr ⟨(q%M,q/M),hrow,hvalue⟩

/-- Filtering by the public intervals and exact product never removes the true pair. -/
theorem verified_complete (N : Int) (m p q : Nat) (ql qh pl ph : Int)
    (hm : 0<m) (hodd : q%2=1)
    (hp : p<(2^m)*(2^m)) (hq : q<(2^m)*(2^m))
    (hprod : (p : Int)*(q : Int)=N)
    (hql : ql≤(q : Int)) (hqh : (q : Int)≤qh)
    (hpl : pl≤(p : Int)) (hph : (p : Int)≤ph) :
    ((p : Int),(q : Int)) ∈ verified N (2^m) ql qh pl ph := by
  apply List.mem_filter.mpr
  refine ⟨candidates_complete N m p q hm hodd hp hq hprod,?_⟩
  simp only [decide_eq_true_eq]
  exact ⟨hql,hqh,hpl,hph,hprod⟩

/-- The finite specification returns its first verified pair. -/
def recover (N : Int) (M : Nat) (ql qh pl ph : Int) : Option (Int × Int) :=
  (verified N M ql qh pl ph).head?

theorem recover_sound (N : Int) (M : Nat) (ql qh pl ph p q : Int)
    (h : recover N M ql qh pl ph=some (p,q)) :
    ql≤q ∧ q≤qh ∧ pl≤p ∧ p≤ph ∧ p*q=N :=
  verified_sound N M ql qh pl ph p q (List.mem_of_head? h)

/-- The finite scan terminates with a verified pair on every covered input. -/
theorem recover_complete (N : Int) (m p q : Nat) (ql qh pl ph : Int)
    (hm : 0<m) (hodd : q%2=1)
    (hp : p<(2^m)*(2^m)) (hq : q<(2^m)*(2^m))
    (hprod : (p : Int)*(q : Int)=N)
    (hql : ql≤(q : Int)) (hqh : (q : Int)≤qh)
    (hpl : pl≤(p : Int)) (hph : (p : Int)≤ph) :
    ∃ r s : Int, recover N (2^m) ql qh pl ph=some (r,s) ∧
      ql≤s ∧ s≤qh ∧ pl≤r ∧ r≤ph ∧ r*s=N := by
  have hmem := verified_complete N m p q ql qh pl ph hm hodd hp hq hprod hql hqh hpl hph
  have hn := List.ne_nil_of_mem hmem
  obtain ⟨⟨r,s⟩,xs,hxs⟩ := List.exists_cons_of_ne_nil hn
  have hr : recover N (2^m) ql qh pl ph=some (r,s) := by simp [recover,hxs]
  exact ⟨r,s,hr,recover_sound N (2^m) ql qh pl ph r s hr⟩

theorem rows_length_exact_half (M : Nat) (heven : M%2=0) :
    (rows M).length = M*M/2 := by
  rw [rows_length]
  have hsplit := Nat.div_add_mod M 2
  have hprodmod : (M*M)%2=0 := by simp [Nat.mul_mod,heven]
  have hprod := Nat.div_add_mod (M*M) 2
  have htwice : 2*((M/2)*M)=M*M := by grind
  omega

theorem verified_length_bound (N : Int) (M : Nat) (ql qh pl ph : Int) :
    (verified N M ql qh pl ph).length ≤ (M/2)*M := by
  have h := List.length_filter_le (l := candidates N M)
    (p := fun (p,q) => decide (ql≤q ∧ q≤qh ∧ pl≤p ∧ p≤ph ∧ p*q=N))
  simpa [verified,candidates_length] using h

/-- A canonical residue and its progression index cannot describe the same q twice. -/
theorem row_coordinates_unique (M a b u v : Nat) (hM : 0<M)
    (ha : a<M) (hb : b<M) (heq : a+M*u=b+M*v) : a=b ∧ u=v := by
  have haeq : (a+M*u)%M=a := by simp [Nat.add_mod,Nat.mod_eq_of_lt ha]
  have hbeq : (b+M*v)%M=b := by simp [Nat.add_mod,Nat.mod_eq_of_lt hb]
  rw [heq,hbeq] at haeq
  refine ⟨haeq.symm,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hM
  omega

theorem smaller_factor_le_sqrt (N p q : Nat) (horder : q≤p)
    (hprod : p*q=N) : q≤N.sqrt := by
  have hsq : q*q≤N := by rw [←hprod]; exact Nat.mul_le_mul_right q horder
  have hroot := Nat.lt_succ_sqrt N
  simp only [Nat.succ_eq_add_one] at hroot
  apply Classical.byContradiction
  intro hn
  have hle : N.sqrt+1≤q := by omega
  have hmono := Nat.mul_self_le_mul_self hle
  omega

/-- The paper's actual public interval (ceil division and floor square root)
retains the true pair in the verified finite list. -/
theorem public_intervals_complete (N m p q : Nat) (ell h : Int)
    (hm : 0<m) (hodd : q%2=1) (hqpos : 0<q) (horder : q≤p)
    (hp : p<(2^m)*(2^m)) (hq : q<(2^m)*(2^m)) (hprod : p*q=N)
    (hpell : ell≤(p : Int)) (hqell : ell≤(q : Int)) (hph : (p : Int)≤h) :
    ((p : Int),(q : Int)) ∈ verified (N : Int) (2^m)
      (max ell (((N : Int)+h-1)/h)) (N.sqrt : Int)
      (max ell (((N : Int)+(N.sqrt : Int)-1)/(N.sqrt : Int))) h := by
  have hqroot := smaller_factor_le_sqrt N p q horder hprod
  have hprodI : (p : Int)*(q : Int)=(N : Int) := by exact_mod_cast hprod
  have hp0 : (0 : Int)<(p : Int) := by omega
  have hq0 : (0 : Int)<(q : Int) := by exact_mod_cast hqpos
  have hroot0 : (0 : Int)<(N.sqrt : Int) := by exact_mod_cast (show 0<N.sqrt by omega)
  have hrootle : (q : Int)≤(N.sqrt : Int) := by exact_mod_cast hqroot
  obtain ⟨_,hql,_,_,hpl,_⟩ := public_factor_bounds (N : Int) (p : Int) (q : Int)
    ell h (N.sqrt : Int) hp0 hq0 hroot0 hpell hqell hph hrootle hprodI.symm
  apply verified_complete (N : Int) m p q _ _ _ _ hm hodd hp hq hprodI
  · omega
  · exact hrootle
  · omega
  · exact hph

/-- Equal factor-width bounds determine the public M, ell, h and root interval;
the finite verified specification contains the original ordered factors. -/
theorem same_width_complete (N n p q : Nat) (hn : 0<n)
    (hodd : q%2=1) (horder : q≤p)
    (hpLo : 2^(n-1)≤p) (hpHi : p<2^n)
    (hqLo : 2^(n-1)≤q) (hqHi : q<2^n) (hprod : p*q=N) :
    let m := (n+1)/2
    let ell : Int := (2^(n-1) : Nat)
    let h : Int := (2^n : Nat)-1
    ((p : Int),(q : Int)) ∈ verified (N : Int) (2^m)
      (max ell (((N : Int)+h-1)/h)) (N.sqrt : Int)
      (max ell (((N : Int)+(N.sqrt : Int)-1)/(N.sqrt : Int))) h := by
  dsimp
  have hm : 0<(n+1)/2 := by omega
  have hpow : 2^n ≤ (2^((n+1)/2))*(2^((n+1)/2)) := by
    rw [←Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide : 0<2)
    omega
  have hqpos : 0<q := by have := Nat.two_pow_pos (n-1); omega
  apply public_intervals_complete N ((n+1)/2) p q _ _ hm hodd hqpos horder
    (Nat.lt_of_lt_of_le hpHi hpow) (Nat.lt_of_lt_of_le hqHi hpow) hprod
  · exact_mod_cast hpLo
  · exact_mod_cast hqLo
  · have hpi : (p : Int)<(2 : Int)^n := by exact_mod_cast hpHi
    omega

end RSA.BoundedRecovery.Affine
