import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Fintype.Card

namespace IdempotentFactoring

abbrev Root (n : ℕ) := {x : ZMod n // x * x = x}

def zeroRoot (n : ℕ) : Root n := ⟨0, by simp⟩
def oneRoot (n : ℕ) : Root n := ⟨1, by simp⟩

theorem proper_gcd {n x : ℕ} (hx : 2 ≤ x) (hlt : x < n)
    (hd : n ∣ x * (x-1)) : 1 < n.gcd x ∧ n.gcd x < n ∧ n.gcd x ∣ n := by
  have hpos := Nat.gcd_pos_of_pos_right n (by omega : 0 < x)
  have hne : n.gcd x ≠ 1 := by
    intro one
    have hc : n.Coprime x := one
    have ds := hc.dvd_of_dvd_mul_left hd
    have := Nat.le_of_dvd (by omega : 0 < x-1) ds
    omega
  have hle := Nat.le_of_dvd (by omega : 0 < x) (Nat.gcd_dvd_right n x)
  exact ⟨by omega, by omega, Nat.gcd_dvd_left n x⟩

def rootCRT {a b : ℕ} (h : a.Coprime b) : Root (a*b) ≃ Root a × Root b where
  toFun x := (⟨(ZMod.chineseRemainder h x.1).1, by
                 have eq := congrArg (fun t => (ZMod.chineseRemainder h t).1) x.2
                 simpa using eq⟩,
               ⟨(ZMod.chineseRemainder h x.1).2, by
                 have eq := congrArg (fun t => (ZMod.chineseRemainder h t).2) x.2
                 simpa using eq⟩)
  invFun y := ⟨(ZMod.chineseRemainder h).symm (y.1.1, y.2.1), by
                apply (ZMod.chineseRemainder h).injective
                simp [y.1.2, y.2.2]⟩
  left_inv x := by apply Subtype.ext; exact (ZMod.chineseRemainder h).symm_apply_apply x.1
  right_inv x := by
    have eq := (ZMod.chineseRemainder h).apply_symm_apply (x.1.1,x.2.1)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (Subtype.ext (congrArg Prod.snd eq))

theorem primary_root {p k : ℕ} (hp : p.Prime) (_hk : 0 < k) (x : Root (p^k)) :
    x.1 = 0 ∨ x.1 = 1 := by
  have : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  by_cases hv : x.1.val = 0
  · left
    simpa [hv] using (ZMod.natCast_zmod_val x.1).symm
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hv
  have ex : (↑(t+1) : ZMod (p^k)) = x.1 := by
    simpa only [ht, Nat.succ_eq_add_one] using ZMod.natCast_zmod_val x.1
  have div : p^k ∣ (t+1)*t := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have e : x.1 * (x.1-1) = 0 := by rw [mul_sub, x.2, mul_one, sub_self]
    rw [← ex] at e
    simpa using e
  by_cases ht1 : p ∣ t+1
  · have hnt : ¬ p ∣ t := by
      intro ht0
      exact hp.not_dvd_one (by simpa using Nat.dvd_sub ht1 ht0)
    have hd := (hp.coprime_pow_of_not_dvd (m:=k) hnt).symm.dvd_of_dvd_mul_right div
    exact Or.inl (ex.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hd))
  · have hd := (hp.coprime_pow_of_not_dvd (m:=k) ht1).symm.dvd_of_dvd_mul_left div
    exact Or.inr (by rw [← ex, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr hd]; simp)

theorem root_card (n : ℕ) : n ≠ 0 → Nat.card (Root n) = 2^n.primeFactors.card := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one =>
    intro _
    let : Unique (Root 1) := ⟨⟨zeroRoot 1⟩, fun _ => Subsingleton.elim _ _⟩
    simp
  | prime_pow p k hp hk =>
    intro _
    have ha : 1 < p^k := hp.one_lt.trans_le (Nat.le_self_pow hk.ne' p)
    have : Fact (1 < p^k) := ⟨ha⟩
    let f : Bool → Root (p^k) := fun t => if t then oneRoot _ else zeroRoot _
    have hf : Function.Bijective f := by
      constructor
      · intro x y he
        cases x <;> cases y <;> first | rfl | (apply False.elim; simpa [f,zeroRoot,oneRoot] using congrArg Subtype.val he)
      · intro y
        rcases primary_root hp hk y with h | h
        · exact ⟨false, Subtype.ext h.symm⟩
        · exact ⟨true, Subtype.ext h.symm⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.primeFactors_prime_pow hk.ne' hp]
    simp
  | coprime a b ha hb hab ih1 ih2 =>
    intro _
    have : NeZero a := ⟨by omega⟩
    have : NeZero b := ⟨by omega⟩
    rw [Nat.card_congr (rootCRT hab), Nat.card_prod, ih1 (by omega), ih2 (by omega),
        hab.primeFactors_mul, Finset.card_union_of_disjoint, pow_add]
    exact hab.disjoint_primeFactors


def flip {n : ℕ} (x : Root n) : Root n :=
  ⟨1-x.1, by rw [sub_mul, one_mul, mul_sub, mul_one, x.2, sub_self, sub_zero]⟩

@[simp] theorem flip_flip {n : ℕ} (x : Root n) : flip (flip x) = x := by
  apply Subtype.ext
  change 1-(1-x.1) = x.1
  abel

theorem flip_ne {n : ℕ} (hn : 1 < n) (x : Root n) : flip x ≠ x := by
  have : Fact (1 < n) := ⟨hn⟩
  intro he
  have eq : 1-x.1 = x.1 := congrArg Subtype.val he
  have hz : x.1 * (1-x.1) = 0 := by rw [mul_sub,mul_one,x.2,sub_self]
  rw [eq,x.2] at hz
  rw [hz,sub_zero] at eq
  exact one_ne_zero eq

abbrev Lower (n : ℕ) := {x : Root n // x.1.val < (flip x).1.val}
abbrev Half (n : ℕ) := {x : Root n // 2 ≤ x.1.val ∧ x.1.val ≤ (n+1)/2}

theorem lower_ne_flip {n : ℕ} (u v : Lower n) : u.1 ≠ flip v.1 := by
  intro he
  have hu := u.2
  rw [he, flip_flip] at hu
  exact (Nat.lt_asymm hu) v.2

noncomputable def oriented {n : ℕ} (hn : 1 < n) : Lower n × Bool ≃ Root n := by
  let f : Lower n × Bool → Root n := fun t => if t.2 then flip t.1.1 else t.1.1
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨u, i⟩ ⟨v, j⟩ he
    cases i <;> cases j <;> simp only [f, Bool.false_eq_true, ↓reduceIte] at he
    · exact Prod.ext (Subtype.ext he) rfl
    · exact False.elim (lower_ne_flip u v he)
    · exact False.elim (lower_ne_flip v u he.symm)
    · exact Prod.ext (Subtype.ext (by simpa using congrArg flip he)) rfl
  · intro x
    have : NeZero n := ⟨by omega⟩
    have ne : x.1.val ≠ (flip x).1.val := by
      intro eq
      exact flip_ne hn x (Subtype.ext (ZMod.val_injective n eq.symm))
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨(⟨x,h⟩,false),rfl⟩
    · exact ⟨(⟨flip x,by simpa using h⟩,true),flip_flip x⟩

theorem flip_val {n : ℕ} (hn : 1 < n) (x : Root n) (hx : 2 ≤ x.1.val) :
    (flip x).1.val = n+1-x.1.val := by
  have : NeZero n := ⟨by omega⟩
  have hlt := ZMod.val_lt x.1
  have hcast : (↑(n+1-x.1.val) : ZMod n) = 1 - x.1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add,
        Nat.cast_one, ZMod.natCast_zmod_val]
  change (1-x.1).val = _
  rw [← hcast, ZMod.val_natCast_of_lt (by omega)]

theorem lower_iff {n : ℕ} (hn : 1 < n) (x : Root n) (hx : 2 ≤ x.1.val) :
    x.1.val < (flip x).1.val ↔ x.1.val ≤ (n+1)/2 := by
  have : NeZero n := ⟨by omega⟩
  have ne : (flip x).1.val ≠ x.1.val :=
    fun eq => flip_ne hn x (Subtype.ext (ZMod.val_injective n eq))
  have hv := flip_val hn x hx
  have hlt := ZMod.val_lt x.1
  omega

def lowerZero {n : ℕ} (hn : 1 < n) : Lower n :=
  ⟨zeroRoot n, by
    have : Fact (1 < n) := ⟨hn⟩
    simp [flip,zeroRoot,ZMod.val_one]⟩

def lowerNonzero {n : ℕ} (hn : 1 < n) :
    {u : Lower n // u ≠ lowerZero hn} ≃ Half n where
  toFun u := ⟨u.1.1, by
    have : NeZero n := ⟨by omega⟩
    have : Fact (1 < n) := ⟨hn⟩
    have hz : u.1.1.1.val ≠ 0 := by
      intro h
      exact u.2 (Subtype.ext (Subtype.ext (ZMod.val_injective n (by simpa [lowerZero,zeroRoot] using h))))
    have ho : u.1.1.1.val ≠ 1 := by
      intro h
      have e : u.1.1.1 = 1 := ZMod.val_injective n (by simpa [ZMod.val_one] using h)
      have hl := u.1.2
      simp [flip,e] at hl
    have hx : 2 ≤ u.1.1.1.val := by omega
    exact ⟨hx,(lower_iff hn _ hx).mp u.1.2⟩⟩
  invFun u := ⟨⟨u.1,(lower_iff hn _ u.2.1).mpr u.2.2⟩,by
    intro h
    have he := congrArg (fun v : Lower n => v.1.1.val) h
    have hz : u.1.1.val = 0 := by simpa [lowerZero,zeroRoot] using he
    have := u.2.1
    omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem half_card_identity {n : ℕ} (hn : 1 < n) :
    2 * (Nat.card (Half n) + 1) = 2^n.primeFactors.card := by
  classical
  have : NeZero n := ⟨by omega⟩
  have h1 := Nat.card_congr (oriented hn)
  rw [Nat.card_prod] at h1
  have h2 := Nat.card_congr (Equiv.optionSubtypeNe (lowerZero hn))
  rw [Finite.card_option, Nat.card_congr (lowerNonzero hn)] at h2
  rw [← root_card n (by omega), ← h1, ← h2]
  simp [Nat.mul_comm]

theorem half_odd {n : ℕ} (hn : 1 < n) :
    Nat.card (Half n) % 2 = 1 ↔ 2 ≤ n.primeFactors.card := by
  have h := half_card_identity hn
  generalize n.primeFactors.card = k at *
  cases k with
  | zero => simp at h
  | succ k =>
    cases k with
    | zero => simp at h; omega
    | succ k => simp only [pow_succ] at h; omega


/-- The closed prefix is deliberately restricted to candidates starting at two. -/
def prefixSet (n k : ℕ) : Finset ℕ :=
  (Finset.range (k+1)).filter (fun x => 2 ≤ x ∧ n ∣ x*(x-1))

@[simp] theorem mem_prefix {n k x : ℕ} :
    x ∈ prefixSet n k ↔ x ≤ k ∧ 2 ≤ x ∧ n ∣ x*(x-1) := by
  simp [prefixSet]

theorem cast_root_iff {n x : ℕ} (hx : 1 ≤ x) :
    (x : ZMod n)*(x : ZMod n) = x ↔ n ∣ x*(x-1) := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_sub hx, Nat.cast_one,
    mul_sub, mul_one, sub_eq_zero]

def halfEquiv {n : ℕ} (hn : 1 < n) : Half n ≃ ↥(prefixSet n ((n+1)/2)) := by
  have : NeZero n := ⟨by omega⟩
  exact {
    toFun := fun r => ⟨r.1.1.val,mem_prefix.mpr ⟨r.2.2, r.2.1,
      (cast_root_iff (by have := r.2.1; omega)).mp (by
        simpa only [ZMod.natCast_zmod_val] using r.1.2)⟩⟩
    invFun := fun v => ⟨⟨(v.1 : ZMod n),
      (cast_root_iff (by have := (mem_prefix.mp v.2).2.1; omega)).mpr (mem_prefix.mp v.2).2.2⟩,
      by
        have h0 := mem_prefix.mp v.2
        have hlt : v.1 < n := by omega
        simpa only [ZMod.val_natCast_of_lt hlt] using And.intro h0.2.1 h0.1⟩
    left_inv := fun r => Subtype.ext (Subtype.ext (ZMod.natCast_zmod_val r.1.1))
    right_inv := fun v => Subtype.ext (ZMod.val_natCast_of_lt (n:=n) (a:=v.1) (by have := (mem_prefix.mp v.2).1; omega)) }

def parity (n k : ℕ) : Bool := decide ((prefixSet n k).card % 2 = 1)

theorem top_parity {n : ℕ} (hn : 1 < n) :
    parity n ((n+1)/2) = true ↔ 2 ≤ n.primeFactors.card := by
  have h := Nat.card_congr (halfEquiv hn)
  rw [@Nat.card_eq_fintype_card ↥(prefixSet n ((n+1)/2)) _, Fintype.card_coe] at h
  simpa [parity,h] using half_odd hn

/-- Endpoints l,r encode the prefix interval (l,r]. -/
def isolate (ask : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, l, _ => l+1
  | f+1, l, r => if r ≤ l+1 then r
                 else if ask l = ask ((l+r)/2) then isolate ask f ((l+r)/2) r
                 else isolate ask f l ((l+r)/2)

theorem isolate_spec (ask : ℕ → Bool) (fuel l r : ℕ) (hlt : l < r)
    (hwidth : r ≤ l+2^fuel) (hdiff : ask l ≠ ask r) :
    let x := isolate ask fuel l r
    l < x ∧ x ≤ r ∧ ask (x-1) ≠ ask x := by
  induction fuel generalizing l r with
  | zero =>
    have e : r = l+1 := by simp at hwidth; omega
    subst r
    simpa [isolate] using hdiff
  | succ f ih =>
    dsimp only
    by_cases done : r ≤ l+1
    · have e : r = l+1 := by omega
      subst r; simpa [isolate] using hdiff
    · have w := hwidth
      rw [pow_succ] at w
      let m := (l+r)/2
      have h1 : l < m := by dsimp [m]; omega
      have h2 : m < r := by dsimp [m]; omega
      have w1 : m ≤ l+2^f := by dsimp [m]; omega
      have w2 : r ≤ m+2^f := by dsimp [m]; omega
      by_cases e : ask l = ask m
      · have h := ih m r h2 w2 (by rwa [← e])
        simpa [isolate,done,m,e] using And.intro (h1.trans h.1) h.2
      · have h := ih l m h1 w1 e
        simpa [isolate,done,m,e] using And.intro h.1 (And.intro (h.2.1.trans h2.le) h.2.2)

theorem flip_implies_root {n x : ℕ} (hx : 0 < x) (h : parity n (x-1) ≠ parity n x) :
    2 ≤ x ∧ n ∣ x*(x-1) := by
  by_contra bad
  have hp : prefixSet n (x-1) = prefixSet n x := by
    ext y
    simp only [mem_prefix]
    by_cases ey : y = x
    · subst y; simp [bad]
    · omega
  exact h (by simp [parity,hp])

/-- A complete positive answer on the fixed half-interval yields a proper divisor. -/
theorem split_when_multiple {n b : ℕ} (hn : 1 < n) (hw : n ≤ 2^b)
    (hm : 2 ≤ n.primeFactors.card) :
    let x := isolate (parity n) b 1 ((n+1)/2)
    1 < n.gcd x ∧ n.gcd x < n ∧ n.gcd x ∣ n := by
  have first : parity n 1 = false := by
    have h : prefixSet n 1 = ∅ := by ext y; simp; omega
    simp [parity,h]
  have top := (top_parity hn).mpr hm
  have ne : parity n 1 ≠ parity n ((n+1)/2) := by rw [first,top]; decide
  have hlt : 1 < (n+1)/2 := by
    by_contra! hc
    have e : (n+1)/2 = 1 := by omega
    rw [e] at ne; exact ne rfl
  have hx := isolate_spec (parity n) b 1 ((n+1)/2) hlt (by omega) ne
  have hd := flip_implies_root (by omega : 0 < isolate (parity n) b 1 ((n+1)/2)) hx.2.2
  exact proper_gcd hd.1 (by omega) hd.2

theorem large_prime_unique {X t p q : ℕ} (ht : 0 < t) (ht' : t < X*X)
    (hp : p.Prime) (hq : q.Prime) (pl : X ≤ p) (ql : X ≤ q)
    (pd : p ∣ t) (qd : q ∣ t) : p = q := by
  by_contra ne
  have hd := ((Nat.coprime_primes hp hq).mpr ne).mul_dvd_of_dvd_of_dvd pd qd
  have := Nat.le_of_dvd ht hd
  have := Nat.mul_le_mul pl ql
  omega

#print axioms root_card
#print axioms top_parity
#print axioms split_when_multiple
#print axioms large_prime_unique

end IdempotentFactoring
