import Init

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

theorem period_remainder {p r : Nat} (one : 2^r % p = 1) (e : Nat) :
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

theorem prime_pair_divisors {d p q : Nat} (hp : Prime p) (hq : Prime q)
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


/-- Pigeonhole gives a positive return by step q for any valid order. -/
theorem order_le_modulus {q s : Nat} (large : 2<q) (odd : q%2=1)
    (ord : IsOrder q s) : s≤q := by
  obtain ⟨i,j,ij,jq,eq⟩ := same_value q (fun t => 2^t%q) (fun t _ => Nat.mod_lt _ (by omega))
  have shift : j-i+i=j := by omega
  have hit := cancel_prefix odd large i (j-i) (by simpa only [shift] using eq)
  have div := (ord.2 (j-i)).mp hit
  have := Nat.le_of_dvd (by omega : 0<j-i) div
  omega

end OrderSearch
