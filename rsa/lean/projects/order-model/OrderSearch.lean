import Std

/-!
# Order witnesses for deterministic exponent/GCD splitting

Lean 4.19.0, standard library. Theorems concern positive exponents for a
single base on products of two distinct odd primes. A multiplication in the
chain model combines two powers already computed. GCD probes and searching
for the chain are outside the multiplication count.
-/

namespace OrderSearch

def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- A valid order describes *all* exponents returning the residue one. -/
def IsOrder (p r : Nat) : Prop := 0 < r ∧ ∀ e, 2^e % p = 1 ↔ r ∣ e

private theorem same_value (m : Nat) (f : Nat → Nat) (range : ∀ i, i ≤ m → f i < m) :
    ∃ i j, i < j ∧ j ≤ m ∧ f i = f j := by
  induction m generalizing f with
  | zero => have bad := range 0 (by omega); omega
  | succ m ih =>
    by_cases pair : ∃ i, i < m+1 ∧ f i = f (m+1)
    · obtain ⟨i, hi, eq⟩ := pair
      exact ⟨i, m+1, hi, Nat.le_refl _, eq⟩
    · let x := f (m+1)
      let g i := if f i < x then f i else f i - 1
      have distinct (i) (hi : i ≤ m) : f i ≠ x := fun eq => pair ⟨i, by omega, eq⟩
      have xmax : x ≤ m := by have := range (m+1) (by omega); dsimp [x]; omega
      have gr (i) (hi : i ≤ m) : g i < m := by
        have fi := range i (by omega)
        have ne := distinct i hi
        dsimp [g]
        split <;> omega
      obtain ⟨i,j,ij,jm,eq⟩ := ih g gr
      refine ⟨i,j,ij,by omega,?_⟩
      have ni := distinct i (by omega)
      have nj := distinct j jm
      by_cases li : f i < x <;> by_cases lj : f j < x <;> simp [g,li,lj] at eq <;> omega

private theorem twice_mod {x p : Nat} (hx : x < p) :
    (2*x)%p = if 2*x < p then 2*x else 2*x-p := by
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega : p ≤ 2*x), Nat.mod_eq_of_lt (by omega)]

private theorem cancel_double {a b p : Nat} (odd : p%2=1) (pos : 2 < p)
    (eq : (a*2)%p = (b*2)%p) : a%p = b%p := by
  rw [Nat.mul_mod a 2 p, Nat.mul_mod b 2 p, Nat.mod_eq_of_lt pos, Nat.mul_comm (a%p) 2,
      Nat.mul_comm (b%p) 2, twice_mod (Nat.mod_lt a (by omega)),
      twice_mod (Nat.mod_lt b (by omega))] at eq
  split at eq <;> split at eq <;> omega

private theorem cancel_prefix {p : Nat} (odd : p%2=1) (pos : 2<p) (i j : Nat)
    (eq : 2^i % p = 2^(j+i) % p) : 2^j % p = 1 := by
  induction i with
  | zero => simpa [Nat.mod_eq_of_lt (by omega : 1<p)] using eq.symm
  | succ i ih =>
    apply ih
    apply cancel_double odd pos
    simpa only [Nat.add_succ, Nat.pow_succ] using eq

private theorem minimal {P : Nat → Prop} (k : Nat) (good : P k) :
    ∃ r, P r ∧ ∀ j, j < r → ¬P j := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases earlier : ∃ j, j<k ∧ P j
    · obtain ⟨j, jk, hit⟩ := earlier
      exact ih j jk hit
    · exact ⟨k, good, fun j jk hit => earlier ⟨j,jk,hit⟩⟩

private theorem add_period {p r : Nat} (one : 2^r % p = 1) (e : Nat) :
    2^(e+r) % p = 2^e % p := by
  rw [Nat.pow_add, Nat.mul_mod, one, Nat.mul_one, Nat.mod_mod]

private theorem period_remainder {p r : Nat} (one : 2^r % p = 1) (e : Nat) :
    2^e % p = 2^(e%r) % p := by
  have periodic (t k : Nat) : 2^(t+k*r) % p = 2^t % p := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, add_period one, ih]
  have rebuild := Nat.mod_add_div e r
  rw [Nat.mul_comm r] at rebuild
  exact (congrArg (fun s => 2^s % p) rebuild).symm.trans (periodic (e%r) (e/r))

/-- Doubling permutes residues modulo an odd p. Some positive return is the
least return, and Euclidean division proves that it divides every return. -/
theorem order_exists {p : Nat} (pos : 2<p) (odd : p%2=1) : ∃ r, IsOrder p r := by
  obtain ⟨i,j,ij,_,eq⟩ := same_value p (fun k => 2^k%p) (fun k _ => Nat.mod_lt _ (by omega))
  have sum : j-i+i = j := by omega
  have hit := cancel_prefix odd pos i (j-i) (by simpa only [sum] using eq)
  obtain ⟨r, ⟨rp, returns⟩, first⟩ := minimal (P := fun k => 0<k ∧ 2^k%p=1)
    (j-i) ⟨by omega, hit⟩
  refine ⟨r, rp, fun e => ?_⟩
  rw [period_remainder returns e]
  constructor
  · intro found
    have smaller := Nat.mod_lt e rp
    have no := first (e%r) smaller
    exact Nat.dvd_of_mod_eq_zero (by by_cases z : e%r=0; exact z; exact False.elim (no ⟨by omega,found⟩))
  · intro dvd
    rw [Nat.mod_eq_zero_of_dvd dvd]
    exact Nat.mod_eq_of_lt (by omega : 1 < p)

private theorem div_pred_iff {p x : Nat} (hp : 1<p) (hx : 0<x) :
    p ∣ x-1 ↔ x%p = 1 := by
  constructor
  · rintro ⟨k,h⟩
    have eq : x = 1+p*k := by omega
    rw [eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · intro one
    have eq := Nat.mod_add_div x p
    rw [one] at eq
    exact ⟨x/p, by omega⟩

def Separates (r s e : Nat) : Prop := (r ∣ e ∧ ¬s ∣ e) ∨ (s ∣ e ∧ ¬r ∣ e)

def Hit (p q e : Nat) : Prop :=
  let d := (2^e-1).gcd (p*q)
  1<d ∧ d<p*q

private theorem prime_pair_divisors {d p q : Nat} (hp : Prime p) (hq : Prime q)
    (dvd : d ∣ p*q) : d=1 ∨ d=p ∨ d=q ∨ d=p*q := by
  obtain ⟨u,v,up,vq,eq⟩ := Nat.dvd_mul.mp dvd
  rcases hp.2 u up with a|a <;> rcases hq.2 v vq with b|b <;> simp_all

private theorem gcd_split_iff {p q x : Nat} (hp : Prime p) (hq : Prime q) (ne : p≠q) :
    (1<x.gcd (p*q) ∧ x.gcd (p*q)<p*q) ↔
    ((p∣x ∧ ¬q∣x) ∨ (q∣x ∧ ¬p∣x)) := by
  let d := x.gcd (p*q)
  have pp := hp.1
  have qp := hq.1
  have pN := Nat.dvd_mul_right p q
  have qN := Nat.dvd_mul_left q p
  have pd : p∣x ↔ p∣d := ⟨fun h => Nat.dvd_gcd h pN, fun h => Nat.dvd_trans h (Nat.gcd_dvd_left _ _)⟩
  have qd : q∣x ↔ q∣d := ⟨fun h => Nat.dvd_gcd h qN, fun h => Nat.dvd_trans h (Nat.gcd_dvd_left _ _)⟩
  have notPQ : ¬p∣q := by intro h; rcases hq.2 _ h with bad|bad <;> omega
  have notQP : ¬q∣p := by intro h; rcases hp.2 _ h with bad|bad <;> omega
  have pLt : p<p*q := by have := Nat.mul_le_mul_left p qp; omega
  have qLt : q<p*q := by have := Nat.mul_le_mul_right q pp; omega
  have casesD := prime_pair_divisors hp hq (Nat.gcd_dvd_right x (p*q))
  change d = 1 ∨ d=p ∨ d=q ∨ d=p*q at casesD
  change (1<d ∧ d<p*q) ↔ _
  rw [pd,qd]
  rcases casesD with h|h|h|h <;> rw [h]
  · simp [Nat.dvd_one, show p≠1 by omega, show q≠1 by omega]
  · simp [Nat.dvd_refl, notQP, pLt, show 1<p by omega]
  · simp [Nat.dvd_refl, notPQ, qLt, show 1<q by omega]
  · simp [pN,qN]

theorem hit_iff_separates {p q r s : Nat} (hp : Prime p) (hq : Prime q) (ne : p ≠ q)
    (rp : IsOrder p r) (sq : IsOrder q s) (e : Nat) : Hit p q e ↔ Separates r s e := by
  unfold Hit Separates
  have a := div_pred_iff (p:=p) (x:=2^e) (by have := hp.1; omega) (Nat.two_pow_pos _)
  have b := div_pred_iff (p:=q) (x:=2^e) (by have := hq.1; omega) (Nat.two_pow_pos _)
  rw [gcd_split_iff hp hq ne, a, b, rp.2, sq.2]

theorem equal_orders_never {r e : Nat} : ¬Separates r r e := by
  rintro (⟨yes,no⟩|⟨yes,no⟩) <;> exact no yes

theorem first_exponent {r s : Nat} (rp : 0<r) (sp : 0<s) (ne : r≠s) :
    Separates r s (min r s) ∧ ∀ e, 0<e → Separates r s e → min r s ≤ e := by
  constructor
  · rcases Nat.le_total r s with le|le
    · rw [Nat.min_eq_left le]
      exact Or.inl ⟨Nat.dvd_refl _, fun h => ne (Nat.le_antisymm le (Nat.le_of_dvd rp h))⟩
    · rw [Nat.min_eq_right le]
      exact Or.inr ⟨Nat.dvd_refl _, fun h => ne (Nat.le_antisymm (Nat.le_of_dvd sp h) le)⟩
  · intro e ep hit
    rcases hit with ⟨h,_⟩|⟨h,_⟩
    · exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_of_dvd ep h)
    · exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_of_dvd ep h)

/-- Exact condition for some exponent dividing the available exponent L to split. -/
theorem divisor_budget {r s L : Nat} (rp : 0<r) (sp : 0<s) :
    (∃ e, 0<e ∧ e∣L ∧ Separates r s e) ↔ r≠s ∧ (r∣L ∨ s∣L) := by
  constructor
  · rintro ⟨e,_,divides,hit⟩
    refine ⟨fun eq => equal_orders_never (eq ▸ hit), ?_⟩
    rcases hit with ⟨h,_⟩|⟨h,_⟩
    · exact Or.inl (Nat.dvd_trans h divides)
    · exact Or.inr (Nat.dvd_trans h divides)
  · rintro ⟨ne,h|h⟩
    · by_cases also : s∣r
      · exact ⟨s,sp,Nat.dvd_trans also h,Or.inr ⟨Nat.dvd_refl _,fun other => ne (Nat.dvd_antisymm other also)⟩⟩
      · exact ⟨r,rp,h,Or.inl ⟨Nat.dvd_refl _,also⟩⟩
    · by_cases also : r∣s
      · exact ⟨r,rp,Nat.dvd_trans also h,Or.inl ⟨Nat.dvd_refl _,fun other => ne (Nat.dvd_antisymm also other)⟩⟩
      · exact ⟨s,sp,h,Or.inr ⟨Nat.dvd_refl _,also⟩⟩

/-- Each step represents multiplication of any two previously computed powers. -/
inductive Chain : Nat → List Nat → Prop
  | start : Chain 0 [1]
  | step {k xs x y} : Chain k xs → x∈xs → y∈xs → Chain (k+1) ((x+y)::xs)

theorem chain_bound {k xs} (c : Chain k xs) : ∀ e∈xs, 0<e ∧ e≤2^k := by
  induction c with
  | start => intro e he; simp at he; subst e; decide
  | @step k xs x y c hx hy ih =>
    intro e he
    have a := ih x hx
    have b := ih y hy
    rw [Nat.pow_succ]
    rcases List.mem_cons.mp he with h|h
    · omega
    · have := ih e h; omega

/-- A successful multiplication-only chain must at least reach the smaller order. -/
theorem successful_chain_lower {r s e k xs} (rp : 0<r) (sp : 0<s)
    (c : Chain k xs) (he : e∈xs) (hit : Separates r s e) : min r s ≤ 2^k := by
  have eh := chain_bound c e he
  have ne : r≠s := fun eq => equal_orders_never (eq ▸ hit)
  exact Nat.le_trans ((first_exponent rp sp ne).2 e eh.1 hit) eh.2


/-! ## Exact obstruction for distinct safe primes -/

private theorem prime_product {p a b : Nat} (hp : Prime p) (h : p∣a*b) : p∣a ∨ p∣b := by
  obtain ⟨u,v,ua,vb,uv⟩ := Nat.dvd_mul.mp h
  have up : u∣p := ⟨v,uv.symm⟩
  rcases hp.2 _ up with one|all
  · rw [one, Nat.one_mul] at uv
    exact Or.inr (uv ▸ vb)
  · exact Or.inl (all ▸ ua)

private theorem two_prime : Prime 2 := by
  refine ⟨by decide, fun d dvd => ?_⟩
  have bound := Nat.le_of_dvd (by decide : 0<2) dvd
  by_cases zero : d=0
  · simp [zero] at dvd
  · omega

private def prodTo (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | k+1 => prodTo f k * f (k+1)

private theorem prod_shift (f : Nat → Nat) (a b : Nat) :
    prodTo f (a+b) = prodTo f a * prodTo (fun i => f (a+i)) b := by
  induction b with
  | zero => simp [prodTo]
  | succ b ih =>
    change prodTo f (a+b) * f (a+b+1) = prodTo f a * (prodTo (fun i => f (a+i)) b * f (a+b+1))
    rw [ih, Nat.mul_assoc]

private theorem prod_mod {p k : Nat} {f g : Nat → Nat}
    (h : ∀ i, 1≤i → i≤k → f i % p = g i % p) : prodTo f k % p = prodTo g k % p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold prodTo
    rw [Nat.mul_mod, Nat.mul_mod (prodTo g k), ih (fun i pos le => h i pos (by omega)),
        h (k+1) (by omega) (by omega)]

private theorem factor_twos (k : Nat) :
    prodTo (fun i => 2*i) k = 2^k * prodTo id k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [prodTo, ih, Nat.pow_succ, id_eq]
    ac_rfl

private theorem odds_evens (k : Nat) :
    prodTo id (k+k) = prodTo (fun i => 2*i) k * prodTo (fun i => 2*i-1) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show (k+1)+(k+1)=k+k+2 by omega]
    simp only [prodTo, id_eq, ih]
    rw [show 2*(k+1)=k+k+2 by omega, show k+k+2-1=k+k+1 by omega]
    ac_rfl

private theorem prime_not_prod {p : Nat} (hp : Prime p) (k : Nat) (bound : k<p) :
    ¬p∣prodTo id k := by
  induction k with
  | zero => intro h; have := Nat.dvd_one.mp h; have := hp.1; omega
  | succ k ih =>
    intro h
    rcases prime_product hp h with left|right
    · exact ih (by omega) left
    · have := Nat.le_of_dvd (by omega : 0<k+1) right
      omega

private theorem div_difference {p x y : Nat} (pp : 0<p) (le : x≤y) (eq : x%p=y%p) :
    p ∣ y-x := by
  have xl := Nat.mod_add_div x p
  have yl := Nat.mod_add_div y p
  rw [← eq] at yl
  have ord := (Nat.le_div_iff_mul_le pp).2 (Nat.le_trans (Nat.div_mul_le_self x p) le)
  refine ⟨y/p-x/p, ?_⟩
  rw [Nat.mul_sub]
  omega

/-- Fermat's little theorem for base two. Doubling the residues 1,...,2k
modulo 2k+1 gives first the evens and then the odds. Cancel the factorial. -/
private theorem fermat_two {k : Nat} (hp : Prime (2*k+1)) :
    2^(2*k) % (2*k+1) = 1 := by
  let p := 2*k+1
  let f := prodTo id (2*k)
  have pp := hp.1
  have ppos : 0<p := by dsimp [p]; omega
  have eq : (2^(2*k)*f)%p = f%p := by
    change (2^(2*k)*prodTo id (2*k))%p = (prodTo id (2*k))%p
    rw [← factor_twos, show 2*k=k+k by omega, prod_shift (fun i => 2*i) k k, odds_evens]
    rw [Nat.mul_mod, Nat.mul_mod (prodTo (fun i => 2*i) k) (prodTo (fun i => 2*i-1) k)]
    have same : prodTo (fun i => 2*(k+i)) k % p = prodTo (fun i => 2*i-1) k % p := by
      apply prod_mod
      intro i pos _
      change 2*(k+i)%p = (2*i-1)%p
      rw [show 2*(k+i)=(2*i-1)+p by dsimp [p]; omega, Nat.add_mod_right]
    rw [same]
  have power := Nat.two_pow_pos (2*k)
  have le : f ≤ 2^(2*k)*f := by simpa using Nat.mul_le_mul_right f (show 1 ≤ 2^(2*k) by omega)
  have div := div_difference ppos le eq.symm
  have rewrite : 2^(2*k)*f - f = (2^(2*k)-1)*f := by rw [Nat.sub_mul, Nat.one_mul]
  rw [rewrite] at div
  have clean := prime_not_prod hp (2*k) (by omega)
  rcases prime_product hp div with left|right
  · exact (div_pred_iff (by omega : 1<2*k+1) power).mp left
  · exact False.elim (clean right)

/-- LCM of the positive integers up to and including B. -/
def commonExponent : Nat → Nat
  | 0 => 1
  | b+1 => (commonExponent b).lcm (b+1)

private theorem small_divides {d : Nat} (dp : 0<d) (B : Nat) (le : d≤B) :
    d∣commonExponent B := by
  induction B with
  | zero => omega
  | succ b ih =>
    by_cases eq : d=b+1
    · subst d; exact Nat.dvd_lcm_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)

private theorem prime_in_lcm {p : Nat} (hp : Prime p) (B : Nat) :
    p∣commonExponent B ↔ p≤B := by
  refine ⟨?_,small_divides (by have := hp.1; omega) B⟩
  intro div
  induction B with
  | zero => have := Nat.dvd_one.mp div; have := hp.1; omega
  | succ b ih =>
    have d := Nat.lcm_dvd (Nat.dvd_mul_right (commonExponent b) (b+1)) (Nat.dvd_mul_left (b+1) (commonExponent b))
    rcases prime_product hp (Nat.dvd_trans div d) with left|right
    · have := ih left; omega
    · exact Nat.le_of_dvd (by omega) right

private theorem safe_order {P r : Nat} (large : 2<P) (prime : Prime P) (safe : Prime (2*P+1))
    (ord : IsOrder (2*P+1) r) : r=P ∨ r=2*P := by
  have factor := (ord.2 (2*P)).mp (fermat_two safe)
  have four : 2^2 % (2*P+1) ≠ 1 := by
    rw [Nat.mod_eq_of_lt (by change 4<2*P+1; omega)]; decide
  have cannot : ¬r∣2 := fun h => four ((ord.2 2).mpr h)
  rcases prime_pair_divisors two_prime prime factor with h|h|h|h
  · exact False.elim (cannot (by rw [h] <;> decide))
  · exact False.elim (cannot (by rw [h] <;> decide))
  · exact Or.inl h
  · exact Or.inr h

/-- With p=2P+1 and q=2Q+1 distinct safe primes, P<Q, a separating divisor of
lcm(1,...,B) exists exactly when B reaches P. -/
theorem safe_cutoff {P Q : Nat} (large : 2<P) (ordered : P<Q) (primeP : Prime P) (primeQ : Prime Q)
    (hp : Prime (2*P+1)) (hq : Prime (2*Q+1)) (B : Nat) :
    (∃ e, 0<e ∧ e∣commonExponent B ∧ Hit (2*P+1) (2*Q+1) e) ↔ P≤B := by
  obtain ⟨r,rp⟩ := order_exists (p:=2*P+1) (by omega) (by omega)
  obtain ⟨s,sq⟩ := order_exists (p:=2*Q+1) (by omega) (by omega)
  have test := hit_iff_separates hp hq (by omega) rp sq
  have rs := safe_order large primeP hp rp
  have ss := safe_order (by omega) primeQ hq sq
  have Pd : P∣r := by rcases rs with h|h <;> rw [h]; exact Nat.dvd_refl _; exact Nat.dvd_mul_left _ _
  have Qd : Q∣s := by rcases ss with h|h <;> rw [h]; exact Nat.dvd_refl _; exact Nat.dvd_mul_left _ _
  constructor
  · rintro ⟨e,positive,covers,hit⟩
    have avail := (divisor_budget rp.1 sq.1).mp ⟨e,positive,covers,(test e).mp hit⟩
    rcases avail.2 with left|right
    · exact (prime_in_lcm primeP B).mp (Nat.dvd_trans Pd left)
    · have := (prime_in_lcm primeQ B).mp (Nat.dvd_trans Qd right); omega
  · intro enough
    have pDiv := small_divides (by omega : 0<P) B enough
    obtain ⟨t,prod⟩ := pDiv
    have even := small_divides (by decide : 0<2) B (by omega)
    rw [prod] at even
    have td : 2∣t := by
      rcases prime_product two_prime even with h|h
      · rcases primeP.2 2 h with bad|bad <;> omega
      · exact h
    obtain ⟨v,ev⟩ := td
    have bound : 2*P∣commonExponent B := by
      refine ⟨v,?_⟩
      rw [prod,ev]
      ac_rfl
    have rHit := (rp.2 (2*P)).mp (fermat_two hp)
    have sMiss : ¬s∣2*P := by
      intro yes
      rcases prime_product primeQ (Nat.dvd_trans Qd yes) with two|other
      · have := Nat.le_of_dvd (by decide : 0<2) two; omega
      · have := Nat.le_of_dvd (by omega : 0<P) other; omega
    exact ⟨2*P, by omega, bound, (test _).mpr (Or.inl ⟨rHit,sMiss⟩)⟩


/-- The actual cumulative LCM exponent already works at P on this family. -/
theorem safe_first_cumulative {P Q : Nat} (large : 2<P) (ord : P<Q) (primeP : Prime P)
    (primeQ : Prime Q) (hp : Prime (2*P+1)) (hq : Prime (2*Q+1)) :
    Hit (2*P+1) (2*Q+1) (commonExponent P) ∧
    ∀ B, B<P → ¬Hit (2*P+1) (2*Q+1) (commonExponent B) := by
  obtain ⟨r,rp⟩ := order_exists (p:=2*P+1) (by omega) (by omega)
  obtain ⟨s,sq⟩ := order_exists (p:=2*Q+1) (by omega) (by omega)
  have test := hit_iff_separates hp hq (by omega) rp sq
  have no : ¬s∣commonExponent P := by
    intro h
    have ss := safe_order (by omega) primeQ hq sq
    have qs : Q∣s := by rcases ss with eq|eq <;> rw [eq]; exact Nat.dvd_refl _; exact Nat.dvd_mul_left _ _
    have impossible := (prime_in_lcm primeQ P).mp (Nat.dvd_trans qs h)
    omega
  obtain ⟨e,_,divides,works⟩ := (safe_cutoff large ord primeP primeQ hp hq P).mpr (Nat.le_refl _)
  constructor
  · apply (test _).mpr
    rcases (test e).mp works with ⟨hit,_⟩|⟨hit,_⟩
    · exact Or.inl ⟨Nat.dvd_trans hit divides,no⟩
    · exact False.elim (no (Nat.dvd_trans hit divides))
  · intro B below early
    have positive : 0<commonExponent B := by
      by_cases z : commonExponent B=0
      · simp [Hit,z] at early
      · omega
    have tooSoon := (safe_cutoff large ord primeP primeQ hp hq B).mp
      ⟨commonExponent B,positive,Nat.dvd_refl _,early⟩
    omega

/-- The optimal base-two witness for 6887 = 71*97 costs exactly six multiplications. -/
theorem six_for_6887 :
    (∃ xs e, Chain 6 xs ∧ e∈xs ∧ Hit 71 97 e) ∧
    ∀ k xs e, k<6 → Chain k xs → e∈xs → ¬Hit 71 97 e := by
  constructor
  · have a : Chain 1 [2,1] := Chain.step (x:=1) (y:=1) Chain.start (by decide) (by decide)
    have b : Chain 2 [3,2,1] := Chain.step (x:=2) (y:=1) a (by decide) (by decide)
    have c := Chain.step (x:=3) (y:=3) b (by decide) (by decide)
    have d := Chain.step (x:=6) (y:=6) c (by decide) (by decide)
    have f := Chain.step (x:=12) (y:=12) d (by decide) (by decide)
    have g := Chain.step (x:=24) (y:=24) f (by decide) (by decide)
    exact ⟨_,48,g,by decide,by unfold Hit; decide⟩
  · intro k xs e short c member
    have bound := (chain_bound c e member).2
    have cap := Nat.pow_le_pow_right (by decide : 0<2) (show k≤5 by omega)
    have finite : ∀ i : Fin 33, ¬(1 < (2^(i:Nat)-1).gcd (71*97) ∧
        (2^(i:Nat)-1).gcd (71*97)<71*97) := by decide
    exact finite ⟨e, by omega⟩

end OrderSearch
#print axioms OrderSearch.order_exists
#print axioms OrderSearch.hit_iff_separates
#print axioms OrderSearch.first_exponent
#print axioms OrderSearch.divisor_budget
#print axioms OrderSearch.successful_chain_lower
#print axioms OrderSearch.safe_cutoff
#print axioms OrderSearch.safe_first_cumulative
#print axioms OrderSearch.six_for_6887
