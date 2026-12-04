import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! # Uniform bounds for finite families of quadratic returns
Proof and formalization by Dom the Developer.
The application to the proper-factor iteration uses the sequences of
Kevin L. Schwartz and Christian N. K. Anderson (OEIS A362681 and A362684).
-/
namespace QuadraticReturns
open Finset

/-- Bounds for one or several backward returns, measured at the smaller root. -/
def Tube (a b e : ℝ) (x y : ℕ) : Prop :=
  y ≤ x ∧ 0 < y ∧ a*y+b < x ∧ ((x:ℝ) - (a*y+b))*y ≤ e

theorem comp {a b e A B E : ℝ} {x y z : ℕ}
    (h : Tube a b e x y) (k : Tube A B E y z) (ha : 0<a) :
    Tube (a*A) (a*B+b) (e+a*E) x z := by
  obtain ⟨hyx,hy,hl,hu⟩ := h
  obtain ⟨hzy,hz,kl,ku⟩ := k
  have hz' : (z:ℝ) ≤ y := by exact_mod_cast hzy
  exact ⟨hzy.trans hyx,hz,by nlinarith [mul_pos ha (sub_pos.mpr kl)],
    by nlinarith [mul_le_mul_of_nonneg_left hz' (sub_nonneg.mpr hl.le),
      mul_le_mul_of_nonneg_left ku ha.le]⟩

theorem rational_bound (m d : ℕ) (hd : 0<d) (b e : ℝ) :
    ∃ N : ℕ, ∀ x y, Tube ((m:ℝ)/d) b e x y → y ≤ N := by
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  let v := (d:ℝ)*b
  let gap := (⌊v⌋+1:ℤ)-v
  have pos : 0 < gap := by
    dsimp [gap]; push_cast; linarith [Int.lt_floor_add_one v]
  obtain ⟨N,hN⟩ := exists_nat_gt ((d:ℝ)*e/gap)
  refine ⟨N,?_⟩
  intro x y h
  obtain ⟨_,hy,hlo,hup⟩ := h
  have key : v < ((d:ℤ)*x-(m:ℤ)*y:ℤ) := by
    push_cast
    dsimp [v]
    have := mul_lt_mul_of_pos_left hlo hD
    field_simp at this ⊢
    nlinarith
  have fl : ⌊v⌋ < (d:ℤ)*x-(m:ℤ)*y := Int.floor_lt.mpr key
  have H : ((⌊v⌋+1:ℤ):ℝ) ≤ ((d:ℤ)*x-(m:ℤ)*y:ℤ) := by exact_mod_cast (show ⌊v⌋+1 ≤ (d:ℤ)*x-(m:ℤ)*y by omega)
  have hscale := mul_le_mul_of_nonneg_left hup hD.le
  have eq : (d:ℝ)*((m:ℝ)/d) = m := by field_simp
  have top : gap*(y:ℝ) ≤ d*e := by
    dsimp [gap,v] at *
    push_cast at *
    nlinarith [mul_le_mul_of_nonneg_right H (by positivity : (0:ℝ) ≤ y),
      congrArg (fun t : ℝ => t*(y:ℝ)^2) eq]
  have hh := (div_lt_iff₀ pos).mp hN
  exact_mod_cast (show (y:ℝ) ≤ N by nlinarith)

theorem conic_tube {x y : ℕ} {a b h : ℝ} (ord : y ≤ x) (hy : 0 < y)
    (ha : 0 < a) (hx : b < x) (hh : 0 < h)
    (eqn : ((x:ℝ)-b)^2 - (a*y)^2 = h) : Tube a b (h/a) x y := by
  have yPos : 0 < (y:ℝ) := by exact_mod_cast hy
  have sumPos : 0 < ((x:ℝ)-b)+a*y := by positivity
  have gapPos : 0 < ((x:ℝ)-b)-a*y := by
    by_contra! no
    nlinarith [mul_nonpos_of_nonpos_of_nonneg no sumPos.le]
  refine ⟨ord, hy, by linarith, (le_div_iff₀ ha).mpr ?_⟩
  nlinarith [mul_nonneg gapPos.le (sub_nonneg.mpr hx.le)]



open Finset
theorem even_block {I : Type*} [Fintype I] [DecidableEq I] (w : List I)
    (h : Fintype.card (I → Fin 2) ≤ w.length) :
    ∃ left mid right : List I, w=left++mid++right ∧ mid≠[] ∧ ∀ i, Even (mid.count i) := by
  let color (t : Fin (w.length+1)) (i : I) : Fin 2 := ⟨((w.take t.val).count i)%2, by omega⟩
  obtain ⟨j,k,hne,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt color (by
    rw [Fintype.card_fin]; omega)
  wlog hj : j.val < k.val generalizing j k
  · have h' : k.val < j.val := by
      have := Fin.val_ne_of_ne hne
      omega
    exact this k j hne.symm heq.symm h'
  let l := w.take j.val
  let t := (w.drop j.val).take (k.val-j.val)
  let r := (w.drop j.val).drop (k.val-j.val)
  have hall : l++t++r=w := by simp [l,t,r,List.append_assoc]
  have hk : k.val ≤ w.length := by omega
  have hj' : j.val ≤ w.length := by omega
  have htl : t.length=k.val-j.val := by simp [t,List.length_take,List.length_drop]; omega
  have hll : l.length=j.val := by simp [l,List.length_take,hj']
  have hprefix : w.take k.val=l++t := by
    have len : (l++t).length=k.val := by rw [List.length_append,hll,htl];omega
    calc
      w.take k.val = (l++t++r).take k.val := congrArg (List.take k.val) hall.symm
      _ = l++t := by simp only [← len, List.take_left]
  refine ⟨l,t,r,hall.symm,fun hz => by rw [hz] at htl; simp at htl; omega,?_⟩
  intro i
  have col := congrArg Fin.val (congrFun heq i)
  change (l.count i)%2=((w.take k.val).count i)%2 at col
  rw [hprefix,List.count_append] at col
  exact ⟨t.count i/2,by omega⟩

theorem rational_even {I : Type*} [DecidableEq I] (w : List I) (a : I → ℝ)
    (m d : I → ℕ) (hd : ∀ i, 0<d i) (sq : ∀ i, a i^2=(m i:ℝ)/d i)
    (ev : ∀ i, Even (w.count i)) :
    ∃ M D : ℕ, 0<D ∧ (w.map a).prod=(M:ℝ)/D := by
  let k (i : I) := w.count i/2
  refine ⟨∏ i ∈ w.toFinset, m i ^ k i, ∏ i ∈ w.toFinset, d i ^ k i,
    Finset.prod_pos (fun i _ => pow_pos (hd i) _),?_⟩
  push_cast
  rw [Finset.prod_list_map_count,← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  have H := ev i
  obtain ⟨z,hz⟩ := H
  have hk : w.count i=2*k i := by dsimp [k]; omega
  rw [hk,pow_mul,sq,div_pow]

variable {I : Type*}
structure Menu (I : Type*) where
  a : I → ℝ
  b : I → ℝ
  e : I → ℝ
  positive : ∀ i, 0 < a i
  num : I → ℕ
  den : I → ℕ
  denPos : ∀ i, 0 < den i
  sq : ∀ i, a i^2=(num i:ℝ)/den i

inductive Walk (f : Menu I) : List I → ℕ → ℕ → Prop
  | nil (x) : Walk f [] x x
  | cons {i w x y z} (h : Tube (f.a i) (f.b i) (f.e i) x y) (dec : y<x)
      (t : Walk f w y z) : Walk f (i::w) x z

private theorem split_walk {f : Menu I} {l r : List I} {x z} (h : Walk f (l++r) x z) :
    ∃ y, Walk f l x y ∧ Walk f r y z := by
  induction l generalizing x with
  | nil => exact ⟨_,.nil _,h⟩
  | cons i l ih =>
    cases h with
    | cons u d t =>
      obtain ⟨y,k,h⟩ := ih t
      exact ⟨y,.cons u d k,h⟩

private theorem dec_walk {f : Menu I} {w : List I} {x z} (h : Walk f w x z) :
    z+w.length ≤ x := by
  induction h with
  | nil => simp
  | cons _ _ _ ih => simp only [List.length_cons];omega

private theorem fixed_tube (f : Menu I) (w : List I) (hne : w≠[]) :
    ∃ b e, ∀ x y, Walk f w x y → Tube ((w.map f.a).prod) b e x y := by
  induction w with
  | nil => contradiction
  | cons i w ih =>
    by_cases hw : w=[]
    · subst w
      refine ⟨f.b i,f.e i,?_⟩
      intro x y h
      cases h with
      | cons u _ t => cases t; simpa using u
    · obtain ⟨b,e,H⟩ := ih hw
      refine ⟨f.a i*b+f.b i,f.e i+f.a i*e,?_⟩
      intro x y h
      cases h with
      | cons u _ t => simpa using comp u (H _ _ t) (f.positive i)

variable [DecidableEq I] [Fintype I]

private theorem long_word_bound (f : Menu I) (w : List I)
    (long : Fintype.card (I → Fin 2) ≤ w.length) :
    ∃ N : ℕ, ∀ x z, Walk f w x z → z ≤ N := by
  obtain ⟨l,t,r,h,hne,even⟩ := even_block w long
  obtain ⟨b,e,H⟩ := fixed_tube f t hne
  obtain ⟨m,d,hd,eq⟩ := rational_even t f.a f.num f.den f.denPos f.sq even
  obtain ⟨N,hN⟩ := rational_bound m d hd b e
  refine ⟨N,?_⟩
  intro x z hw
  rw [h,List.append_assoc] at hw
  obtain ⟨u,_,ht⟩ := split_walk hw
  obtain ⟨v,hm,hr⟩ := split_walk ht
  have hh := H _ _ hm
  rw [eq] at hh
  have := hN _ _ hh
  have := dec_walk hr
  omega

theorem finite_menu_bound (f : Menu I) :
    ∃ B : ℕ, ∀ w x z, Walk f w x z → w.length ≤ B := by
  classical
  let n := Fintype.card (I → Fin 2)
  let W := List.Vector I n
  have ex (v : W) := long_word_bound f v.val (le_of_eq v.property.symm)
  let bound (v : W) := Nat.find (ex v)
  let U := Finset.univ.sup bound
  refine ⟨n+U,?_⟩
  intro w x z hw
  by_cases short : w.length < n
  · omega
  let v : W := ⟨w.take n,by simp [Nat.min_eq_left (by omega : n ≤ w.length)]⟩
  have split : Walk f (w.take n ++ w.drop n) x z := by simpa using hw
  obtain ⟨y,h1,h2⟩ := split_walk split
  have hy := Nat.find_spec (ex v) x y h1
  have hU : bound v ≤ U := Finset.le_sup (f:=bound) (Finset.mem_univ v)
  change y ≤ bound v at hy
  have := dec_walk h2
  simp only [List.length_drop] at this
  omega

/-- Each label specifies one positive branch of a quadratic equation. -/
structure Conic (I : Type*) where
  num : I → ℕ
  den : I → ℕ
  numPos : ∀ i, 0 < num i
  denPos : ∀ i, 0 < den i
  center : I → ℝ
  defect : I → ℝ
  defectPos : ∀ i, 0 < defect i

inductive ConicPath (f : Conic I) : List I → ℕ → ℕ → Prop where
  | nil (x) : ConicPath f [] x x
  | cons {i w} {x y z : ℕ} (hy : 0 < y) (dec : y < x) (branch : f.center i < x)
      (eqn : ((x:ℝ)-f.center i)^2 - (f.num i/f.den i : ℝ)*y^2 = f.defect i)
      (tail : ConicPath f w y z) : ConicPath f (i::w) x z

theorem bounded_conic_paths (f : Conic I) :
    ∃ B : ℕ, ∀ w x z, ConicPath f w x z → w.length ≤ B := by
  let a (i : I) := Real.sqrt ((f.num i:ℝ)/f.den i)
  have pos (i : I) : 0 < a i := Real.sqrt_pos_of_pos (by
    have := f.numPos i; have := f.denPos i; positivity)
  have sq (i : I) : a i^2=(f.num i:ℝ)/f.den i := Real.sq_sqrt (by positivity)
  let g : Menu I := ⟨a,f.center,fun i => f.defect i/a i,pos,f.num,f.den,f.denPos,sq⟩
  obtain ⟨B,hB⟩ := finite_menu_bound g
  refine ⟨B,fun w x z h => hB w x z ?_⟩
  induction h with
  | nil => exact .nil _
  | @cons i w x y z hy dec branch eqn tail ih =>
    apply Walk.cons (i:=i) (y:=y) _ dec ih
    apply conic_tube dec.le hy (pos i) branch (f.defectPos i)
    simpa only [mul_pow,sq] using eqn

/-- Eliminate the two changing prime factors in a square-to-square return.
The coefficient notation is specified in the accompanying proof. -/
theorem return_conic {A B D E m c p q y : ℝ} (ha : 0<A) (hd : 0<D)
    (h1 : A*p^2-B*p+1-B=m*q) (h2 : D*q+1-E=y^2) :
    (c*p-c*B/(2*A))^2-(c^2*m/(A*D))*y^2 =
      c^2*(D*B^2+4*A*(D*(B-1)+m*(E-1)))/(4*D*A^2) := by
  have h : D*(2*A*p-B)^2-4*A*m*y^2 = D*B^2+4*A*(D*(B-1)+m*(E-1)) := by
    linear_combination 4*A*D*h1+4*A*m*h2
  have hA := ha.ne'
  have hD := hd.ne'
  field_simp
  ring_nf at *
  first | linear_combination c^2*h | nlinarith only [congrArg (fun t : ℝ => t*c^2) h]

/-- The proper-factor step, with negative results clipped at zero. -/
def step (x : ℕ) : ℕ :=
  if x = 0 then 0 else 4 * x + 1 - (2 * x).divisors.sum id

/-- Every active starter loses at least two units. The four divisors used
in the bound are distinct precisely when the starter exceeds two. -/
theorem step_le_sub_two {x : ℕ} (hx : 2 < x) : step x ≤ x-2 := by
  have h0 : 2*x ≠ 0 := by omega
  have sub : ({1,2,x,2*x} : Finset ℕ) ⊆ (2*x).divisors := by
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    apply Nat.mem_divisors.mpr
    refine ⟨?_,h0⟩
    rcases hd with rfl|rfl|rfl|rfl <;> simp
  have bound := Finset.sum_le_sum_of_subset (f := id) sub
  have size : ({1,2,x,2*x} : Finset ℕ).sum id = 1+2+x+2*x := by
    simp [Finset.sum_insert, show 1 ≠ x by omega, show 1 ≠ 2*x by omega,
      show 2 ≠ x by omega, show 2 ≠ 2*x by omega, show x ≠ 2*x by omega]
    omega
  rw [size] at bound
  change 1+2+x+2*x ≤ (2*x).divisors.sum id at bound
  simp only [step, show x ≠ 0 by omega, ↓reduceIte]
  omega

private theorem descent {x : ℕ} (h : 2 < step x) : step x < x := by
  by_cases small : x ≤ 2
  · have hk : step x ≤ 2 := by interval_cases x <;> decide
    omega
  · have := step_le_sub_two (show 2 < x by omega)
    omega

/-- One actual two-step return. The starting and ending states are x² and y². -/
structure Return (c m x y : ℕ) : Prop where
  active : 2 < y^2
  factors : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2*c^2).Coprime p ∧ (2*m).Coprime q ∧
    x=c*p ∧ step (x^2)=m*q ∧ step (m*q)=y^2

private def sigma (n : ℕ) := n.divisors.sum id
private theorem sigma_ge {n : ℕ} (hn : 0<n) : n ≤ sigma n := by
  exact Finset.single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl n,hn.ne'⟩)

private theorem divisor_equation {t p k u : ℕ} (ht : 0<t) (hp : p.Prime)
    (hc : (2*t).Coprime p) (hu : 0<u) (hs : step (t*p^k)=u) :
    4*(t*p^k)+1=sigma (2*t)*(∑ j ∈ range (k+1), p^j)+u := by
  have hpos : 0<t*p^k := Nat.mul_pos ht (pow_pos hp.pos _)
  simp only [step,hpos.ne',ite_false] at hs
  simp only [← mul_assoc] at hs
  change 4*t*p^k+1-(∑ j ∈ (2*t*p^k).divisors, j) = u at hs
  rw [(hc.pow_right k).sum_divisors_mul, ← ArithmeticFunction.sigma_one_apply (p^k),
    ArithmeticFunction.sigma_one_apply_prime_pow hp] at hs
  unfold sigma
  change 4*t*p^k+1-(2*t).divisors.sum id*(∑ j ∈ range (k+1), p^j) = u at hs
  rw [← mul_assoc]
  omega

private def firstCoeff (c : ℕ) := 4*c^2 - sigma (2*c^2)
private def secondCoeff (m : ℕ) := 4*m - sigma (2*m)

private theorem parameters {c m x y : ℕ} (hc : 0<c) (hm : 0<m) (r : Return c m x y) :
    0<firstCoeff c ∧ 0<secondCoeff m ∧
    ∃ p q : ℕ, x=c*p ∧
      (firstCoeff c:ℝ)*p^2-sigma (2*c^2)*p+1-sigma (2*c^2)=m*q ∧
      (secondCoeff m:ℝ)*q+1-sigma (2*m)=y^2 ∧
      (sigma (2*c^2):ℝ)<2*(firstCoeff c:ℝ)*p := by
  obtain ⟨active,p,q,hp,hq,hcp,hcq,rfl,s1,s2⟩ := r
  have h₁ := divisor_equation (k:=2) (pow_pos hc 2) hp hcp (Nat.mul_pos hm hq.pos)
    (by simpa only [mul_pow] using s1)
  have h₂ := divisor_equation (k:=1) hm hq hcq (by omega : 0<y^2) (by simpa using s2)
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one] at h₁ h₂
  have b := sigma_ge (show 0<2*c^2 by positivity)
  have e := sigma_ge (show 0<2*m by positivity)
  have bp : 0<sigma (2*c^2) := lt_of_lt_of_le (by positivity) b
  have ep : 1<sigma (2*m) := by omega
  have A : sigma (2*c^2)<4*c^2 := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right (p^2) h, hp.pos, hq.pos]
  have D : sigma (2*m)<4*m := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right q h]
  refine ⟨Nat.sub_pos_of_lt A,Nat.sub_pos_of_lt D,p,q,rfl,?_,?_,?_⟩
  all_goals simp only [firstCoeff,secondCoeff]; push_cast [Nat.cast_sub A.le,Nat.cast_sub D.le]
  · have hh : 4*((c:ℝ)^2*p^2)+1=sigma (2*c^2)*(1+(p:ℝ)+p^2)+m*q := by exact_mod_cast h₁
    nlinarith only [hh]
  · have hh : 4*((m:ℝ)*q)+1=sigma (2*m)*(1+(q:ℝ))+y^2 := by exact_mod_cast h₂
    nlinarith only [hh]
  · have hh : 4*((c:ℝ)^2*p^2)+1=sigma (2*c^2)*(1+(p:ℝ)+p^2)+m*q := by exact_mod_cast h₁
    have bp' : (1:ℝ) ≤ sigma (2*c^2) := by exact_mod_cast bp
    have pp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have mp : 0 < (m:ℝ)*q := by exact_mod_cast Nat.mul_pos hm hq.pos
    have key : (0:ℝ)<((4*c^2-sigma (2*c^2))*p-sigma (2*c^2))*p := by nlinarith only [hh,bp',mp]
    have k := pos_of_mul_pos_left key pp.le
    linarith [show (0:ℝ) ≤ sigma (2*c^2) by positivity]

/-- Consecutive square-to-square returns drawn from a family of cofactor pairs. -/
inductive ReturnPath {J : Type*} (c m : J → ℕ) : List J → ℕ → ℕ → Prop where
  | nil (x) : ReturnPath c m [] x x
  | cons {i w x y z} (r : Return (c i) (m i) x y) (tail : ReturnPath c m w y z) :
      ReturnPath c m (i::w) x z

/-- A fixed finite set of cofactor pairs gives a uniform bound on actual return lengths. -/
theorem bounded_return_paths (c m : I → ℕ) (hc : ∀ i, 0<c i) (hm : ∀ i, 0<m i) :
    ∃ B : ℕ, ∀ w x z, ReturnPath c m w x z → w.length ≤ B := by
  let A i := max 1 (firstCoeff (c i))
  let D i := max 1 (secondCoeff (m i))
  let S i := sigma (2*c i^2)
  let E i := sigma (2*m i)
  have hA (i) : 0 < A i := by dsimp [A]; omega
  have hD (i) : 0 < D i := by dsimp [D]; omega
  let center i := (c i:ℝ)*S i/(2*A i)
  let defect i := (c i:ℝ)^2*((D i:ℝ)*(S i:ℝ)^2+4*A i*((D i:ℝ)*(S i-1)+(m i:ℝ)*(E i-1)))/(4*D i*(A i:ℝ)^2)
  have hS i : 1 ≤ S i := by
    have := sigma_ge (show 0<2*(c i)^2 from by have := hc i; positivity)
    dsimp [S]; have := hc i; nlinarith
  have hE i : 1 ≤ E i := by
    have := sigma_ge (show 0<2*m i from by have := hm i; positivity)
    dsimp [E]; have := hm i; omega
  have hdef i : 0 < defect i := by
    have s : (1:ℝ) ≤ S i := by exact_mod_cast hS i
    have e : (1:ℝ) ≤ E i := by exact_mod_cast hE i
    have : (0:ℝ) < S i := by linarith
    have := sub_nonneg.mpr s
    have := sub_nonneg.mpr e
    have := hc i; have := hm i; have := hA i; have := hD i
    dsimp only [defect]
    positivity
  let g : Conic I := ⟨fun i => (c i)^2*m i,fun i => A i*D i,
    fun i => Nat.mul_pos (pow_pos (hc i) 2) (hm i),fun i => Nat.mul_pos (hA i) (hD i),
    center,defect,hdef⟩
  obtain ⟨B,hB⟩ := bounded_conic_paths g
  refine ⟨B, fun w x z walk => hB w x z ?_⟩
  induction walk with
  | nil => exact .nil _
  | @cons i w x y z r tail ih =>
    obtain ⟨ha,hd,p,q,hx,h1,h2,br⟩ := parameters (hc i) (hm i) r
    have aeq : A i = firstCoeff (c i) := max_eq_right ha
    have deq : D i = secondCoeff (m i) := max_eq_right hd
    obtain ⟨active,pp,qq,_,_,_,_,_,s1,s2⟩ := r
    have dy := descent (x:=m i*qq) (by omega)
    have dx := descent (x:=x^2) (by omega)
    have dxy : y<x := by nlinarith only [s1,s2,dy,dx]
    have ar : 0 < (firstCoeff (c i):ℝ) := by exact_mod_cast ha
    have dr : 0 < (secondCoeff (m i):ℝ) := by exact_mod_cast hd
    apply ConicPath.cons (f:=g) (i:=i) (y:=y) (by nlinarith only [active]) dxy _ _ ih
    · change (c i:ℝ)*S i/(2*A i)<x
      rw [aeq,hx,Nat.cast_mul]
      apply (div_lt_iff₀ (by positivity)).mpr
      dsimp only [S]
      have cp : 0 < (c i:ℝ) := by exact_mod_cast hc i
      nlinarith only [mul_lt_mul_of_pos_left br cp]
    · change ((x:ℝ)-center i)^2-((↑((c i)^2*m i):ℝ)/↑(A i*D i))*y^2=defect i
      simp only [center,defect,S,E,aeq,deq,hx,Nat.cast_mul,Nat.cast_pow]
      exact return_conic ar dr h1 h2

#print axioms bounded_conic_paths
#print axioms return_conic
#print axioms bounded_return_paths
end QuadraticReturns
