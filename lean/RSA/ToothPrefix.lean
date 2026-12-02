import RSA.ToothCatalogue

namespace RSA.ToothPrefix
open RSA.ToothCatalogue
open RSA.ToothMidpoint

/-- Standard multiplicative properties of a prime. The proof below is also
valid in any setting giving these certificates for the two inputs. -/
structure PrimeLaws (p : Nat) : Prop where
  gt_one : 1 < p
  irreducible : ∀ a b : Nat, p = a*b → a=1 ∨ b=1
  euclid : ∀ a b : Nat, p ∣ a*b → p ∣ a ∨ p ∣ b

/-- Usual divisor definition, stated in the standard-library-only project. -/
def primeByDivisors (p : Nat) : Prop := 1<p ∧ ∀ d : Nat, d∣p → d=1 ∨ d=p

theorem prime_laws_iff (p : Nat) : PrimeLaws p ↔ primeByDivisors p := by
  constructor
  · intro h
    refine ⟨h.gt_one,?_⟩
    rintro d ⟨k,e⟩
    rcases h.irreducible d k e with h₁|h₂
    · exact Or.inl h₁
    · subst k; simp at e; exact Or.inr e.symm
  · rintro ⟨hp,divisors⟩
    refine ⟨hp,?_,?_⟩
    · intro a b e
      rcases divisors a ⟨b,e⟩ with h|h
      · exact Or.inl h
      · have eq : p*1=p*b := by simpa [h] using e
        exact Or.inr (Nat.eq_of_mul_eq_mul_left (by omega) eq).symm
    · intro a b hab
      rcases divisors (Nat.gcd p a) (Nat.gcd_dvd_left p a) with hg|hg
      · have hb : p∣Nat.gcd (p*b) (a*b) := Nat.dvd_gcd ⟨b,rfl⟩ hab
        rw [Nat.gcd_mul_right, hg, Nat.one_mul] at hb
        exact Or.inr hb
      · have ha := Nat.gcd_dvd_right p a
        rw [hg] at ha
        exact Or.inl ha

theorem factor_options {p q a b : Nat} (hp : PrimeLaws p) (hq : PrimeLaws q)
    (he : p*q = a*b) : a=1 ∨ a=p ∨ a=q ∨ a=p*q := by
  have hd : p ∣ a*b := ⟨q, he.symm⟩
  have hpos : 0 < p := Nat.zero_lt_of_lt hp.gt_one
  rcases hp.euclid a b hd with ⟨k,hk⟩ | ⟨k,hk⟩
  · have hq' : q = k*b := Nat.eq_of_mul_eq_mul_left hpos (by rw [he,hk]; grind)
    rcases hq.irreducible _ _ hq' with h | h
    · subst k; simp at hk; omega
    · subst b; simp at he; omega
  · have hq' : q = a*k := Nat.eq_of_mul_eq_mul_left hpos (by rw [he,hk]; grind)
    rcases hq.irreducible _ _ hq' with h | h
    · exact Or.inl h
    · subst k; simp at hq'; omega

/-- A squarefree semiprime has exactly one ordered proper factor pair. -/
theorem ordered_unique {p q u v : Nat} (hp : PrimeLaws p) (hq : PrimeLaws q)
    (ord : p<q) (proper : 1<u) (order' : u<v) (eq : p*q=u*v) : u=p ∧ v=q := by
  have pp : 0<p := by have h := hp.gt_one; omega
  have qq : 0<q := by omega
  rcases factor_options hp hq eq with h|h|h|h
  · omega
  · subst u
    exact ⟨rfl,(Nat.eq_of_mul_eq_mul_left pp eq).symm⟩
  · subst u
    have h' : q*p=q*v := by rw [Nat.mul_comm q p]; exact eq
    have hh := Nat.eq_of_mul_eq_mul_left qq h'
    omega
  · have h' : (p*q)*1=(p*q)*v := by simpa [h] using eq
    have hh := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos pp qq) h'
    omega

theorem only_small_divisor {p q a : Nat} (hp : PrimeLaws p) (hq : PrimeLaws q)
    (ordered : p<q) (ha : 1<a) (small : a*a ≤ p*q) :
    a ∣ p*q ↔ a=p := by
  constructor
  · rintro ⟨b,hb⟩
    have qq := Nat.mul_lt_mul_of_pos_right ordered (by have := hq.gt_one; omega : 0<q)
    have hbig : q ≤ p*q := by
      have h := Nat.mul_le_mul_right q (Nat.le_of_lt hp.gt_one)
      simpa using h
    rcases factor_options hp hq hb with h|h|h|h
    · omega
    · exact h
    · subst a; omega
    · have hsmall := Nat.mul_le_mul hbig hbig
      rw [← h] at hsmall
      omega
  · rintro rfl; exact ⟨q,rfl⟩

theorem floor_square_cut {v s : Nat} (h : floorRoot v s) (x : Nat) :
    x ≤ s ↔ x*x ≤ v := by
  obtain ⟨h₁,h₂⟩ := h
  constructor
  · intro h; exact Nat.le_trans (Nat.mul_le_mul h h) h₁
  · intro hx
    by_cases he : s+1 ≤ x
    · have hh := Nat.mul_le_mul he he
      grind
    · omega

def segmentSum (f : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => segmentSum f start k+f (start+k)

theorem singleton_segment (f : Nat → Nat) (a k p : Nat)
    (pointwise : ∀ d, a≤d → d<a+k → f d = if d=p then 1 else 0) :
    segmentSum f a k = if a≤p ∧ p<a+k then 1 else 0 := by
  induction k with
  | zero => simp [segmentSum]
  | succ k ih =>
    have hprev := ih (fun d hd hb => pointwise d hd (by omega))
    have hlast := pointwise (a+k) (by omega) (by omega)
    simp only [segmentSum, hprev, hlast]
    split <;> split <;> split <;> omega

theorem segment_eq_list (f : Nat → Nat) (a k : Nat) :
    segmentSum f a k = (((List.range k).map (fun j => f (a+j))).sum) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [segmentSum, List.range_succ, ih, List.sum_append]

theorem count_divisor_interval {p q A s : Nat} (hp : PrimeLaws p) (hq : PrimeLaws q)
    (ord : p<q) (hA : 2≤A) (hs : floorRoot (p*q) s) :
    prefixOn (p*q) (prefixRange A s) = if A≤p ∧ p≤s then 1 else 0 := by
  have pos : 0 < p*q := Nat.mul_pos (by have := hp.gt_one; omega) (by have := hq.gt_one; omega)
  have h := singleton_segment (jump (p*q)) A (s+1-A) p (by
    intro d hd hu
    have hds : d≤s := by omega
    have hdv := (only_small_divisor hp hq ord (by omega : 1<d) ((floor_square_cut hs d).mp hds))
    have hj := jump_iff (p*q-1) d
    have hpred : p*q-1+1=p*q := by omega
    rw [hpred] at hj
    simpa only [hdv] using hj)
  rw [segment_eq_list] at h
  simp only [prefixOn,prefixRange,List.map_map,Function.comp_def]
  rw [h]
  split <;> split <;> omega

theorem threshold_lower {p q T depth root : Nat} (hp : 1<p) (hT : p≤T)
    (hdepth : depth+p*q=T*T) (hr : floorRoot depth root) :
    prefixStart T root ≤ p ↔ p+q ≤ 2*T := by
  let w := T-p
  have hw : p+w=T := by dsimp [w]; omega
  have hroot := floor_square_cut hr w
  have cut : prefixStart T root ≤ p ↔ w≤root := by
    simp only [prefixStart,Nat.max_le]; dsimp [w]; omega
  rw [cut,hroot]
  constructor
  · intro hw2
    by_cases bad : 2*T < p+q
    · have e := Nat.mul_lt_mul_of_pos_left bad (by omega : 0<p)
      rw [← hw] at e hdepth
      grind
    · omega
  · intro hs
    have e := Nat.mul_le_mul_left p hs
    rw [← hw] at e hdepth
    grind

theorem exact_midpoint {p q T s d R : Nat} (hp : PrimeLaws p) (hq : PrimeLaws q)
    (ord : p<q) (hs : floorRoot (p*q) s) (hT : s≤T)
    (hd : d+p*q=T*T) (hr : floorRoot d R) :
    actualPrefix (p*q) T s R = if p+q≤2*T then 1 else 0 := by
  have hps := (floor_square_cut hs p).mpr (Nat.mul_le_mul_left p (Nat.le_of_lt ord))
  have hc := threshold_lower hp.gt_one (Nat.le_trans hps hT) hd hr
  unfold actualPrefix
  have hA : 2 ≤ prefixStart T R := Nat.le_max_left _ _
  rw [count_divisor_interval hp hq ord hA hs]
  simp only [hc,hps,and_true]

/-- Total definition on all nonnegative thresholds. Both square roots come from N,T. -/
def countAt (N T : Nat) : Nat :=
  if T*T<N then 0 else actualPrefix N T N.sqrt (T*T-N).sqrt

theorem certified_floor (n : Nat) : floorRoot n n.sqrt := by
  refine ⟨Nat.sqrt_le n,?_⟩
  have h := Nat.lt_succ_sqrt n
  change n<(n.sqrt+1)*(n.sqrt+1) at h
  simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using h

theorem prefix_everywhere {p q : Nat} (hp : PrimeLaws p) (hq : PrimeLaws q)
    (ord : p<q) (T : Nat) : countAt (p*q) T = if p+q≤2*T then 1 else 0 := by
  have hs := certified_floor (p*q)
  by_cases below : T*T < p*q
  · have impossible : ¬ p+q≤2*T := by
      intro h
      let v := q-p
      have e : p+v=q := by dsimp [v]; omega
      have sq : 4*(p*q)+v*v=(p+q)*(p+q) := by rw [←e]; grind
      have bound := Nat.mul_le_mul h h
      have e' : (2*T)*(2*T)=4*(T*T) := by grind
      rw [e'] at bound
      omega
    simp [countAt,below,impossible]
  · have enough : (p*q).sqrt≤T := by
      by_cases bad : T+1≤(p*q).sqrt
      · have e := Nat.mul_le_mul bad bad
        have e' : T*T<(T+1)*(T+1) := by grind
        have e'' := hs.1
        omega
      · omega
    have depth : T*T-p*q+p*q=T*T := Nat.sub_add_cancel (by omega)
    unfold countAt
    rw [ite_eq_right below]
    exact exact_midpoint hp hq ord hs enough depth (certified_floor _)

theorem semiprime_prefix {p q : Nat} (hp : primeByDivisors p) (hq : primeByDivisors q)
    (ord : p<q) (T : Nat) : countAt (p*q) T = if p+q≤2*T then 1 else 0 :=
  prefix_everywhere ((prime_laws_iff p).mpr hp) ((prime_laws_iff q).mpr hq) ord T

end RSA.ToothPrefix
