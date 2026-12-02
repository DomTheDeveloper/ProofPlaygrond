import Std

/-! Finite counting identities for low-to-high multiplication carry prediction. -/
namespace CarryInformation

set_option exponentiation.threshold 5000
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

def bit : Bool → Nat
  | false => 0
  | true => 1

def column (a : Nat) (u v : Bool) : Nat := (a + bit u + bit v) / 2

theorem same_digit_iff_equal (a : Nat) (u v : Bool) :
    (a + bit u + bit v) % 2 = a % 2 ↔ u = v := by
  cases u <;> cases v <;> simp [bit] <;> omega

theorem ambiguous_outputs (a : Nat) :
    column a true true = column a false false + 1 := by
  simp [column, bit]
  omega

theorem forced_output (a : Nat) :
    column a true false = column a false true := by simp [column, bit]

/-- A word has a distinguished next bit and a tail. -/
def Word : Nat → Type
  | 0 => Unit
  | n + 1 => Bool × Word n

def total : (n : Nat) → (Word n → Nat) → Nat
  | 0, f => f ()
  | n + 1, f => total n (fun w => f (false, w)) + total n (fun w => f (true, w))

theorem total_add (n : Nat) (f g : Word n → Nat) :
    total n (fun w => f w + g w) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

theorem total_mul (n c : Nat) (f : Word n → Nat) :
    total n (fun w => c * f w) = c * total n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih, Nat.mul_add]

theorem total_mono (n : Nat) {f g : Word n → Nat} (h : ∀ w, f w ≤ g w) :
    total n f ≤ total n g := by
  induction n with
  | zero => exact h ()
  | succ n ih => exact Nat.add_le_add (ih fun w => h (false,w)) (ih fun w => h (true,w))

theorem total_const (n c : Nat) : total n (fun _ => c) = 2^n * c := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total, ih, Nat.pow_succ, Nat.mul_assoc, Nat.two_mul, Nat.mul_add]

/-- The forced node has two operand orientations but one outgoing carry.
At an ambiguous node the marked child agrees with the forecast. -/
inductive Tree : Nat → Type
  | leaf : Tree 0
  | forced {n} (lo hi : Tree n) : Tree (n+1)
  | fork {n} (forecast : Bool) (lo hi : Tree n) : Tree (n+1)

def exactWeight : {n : Nat} → Tree n → Word n → Nat
  | _, .leaf, _ => 1
  | _, .forced lo hi, (b,w) => if b then exactWeight hi w else exactWeight lo w
  | _, .fork f lo hi, (b,w) =>
    if b = f then 2 * (if b then exactWeight hi w else exactWeight lo w) else 0

theorem exact_mass {n : Nat} (t : Tree n) :
    total n (exactWeight t) = 2^n := by
  induction t with
  | leaf => rfl
  | @forced n lo hi il ir => simp [total, exactWeight, il, ir, Nat.pow_succ, Nat.mul_two]
  | @fork n f lo hi il ir =>
    cases f <;> simp [total, exactWeight, total_mul, total_const, il, ir, Nat.pow_succ] <;> omega

/-- Integer weights for the relaxed identity with t = 1 / d. -/
def softWeight (d : Nat) : {n : Nat} → Tree n → Word n → Nat
  | _, .leaf, _ => 1
  | _, .forced lo hi, (b,w) => (d+1) * (if b then softWeight d hi w else softWeight d lo w)
  | _, .fork f lo hi, (b,w) =>
    (if b = f then 2*d else 2) * (if b then softWeight d hi w else softWeight d lo w)

theorem soft_mass (d : Nat) {n : Nat} (t : Tree n) :
    total n (softWeight d t) = (2*(d+1))^n := by
  induction t with
  | leaf => rfl
  | @forced n lo hi il ir =>
    simp only [total, softWeight, Bool.false_eq_true, ite_false, ite_true, total_mul, il, ir, Nat.pow_succ]
    grind
  | @fork n f lo hi il ir =>
    cases f <;> simp [total, softWeight, total_mul, il, ir, Nat.pow_succ] <;> grind

/-- At an equal operand bit use weight a, and at an unequal bit use b. -/
def pairWeight (a b : Nat) : (n : Nat) → Word n → Word n → Nat
  | 0, _, _ => 1
  | n+1, (u,us), (v,vs) => (if u = v then a else b) * pairWeight a b n us vs

theorem pair_row (a b n : Nat) (u : Word n) :
    total n (pairWeight a b n u) = (a+b)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases u with ⟨u,us⟩
    cases u <;> simp [total, pairWeight, total_mul, ih, Nat.pow_succ, Nat.add_mul,
      Nat.mul_comm, Nat.add_comm]

theorem pair_mass (a b n : Nat) :
    total n (fun u => total n (pairWeight a b n u)) = 2^n * (a+b)^n := by
  simp [pair_row, total_const]

/-- Adding a list of possible forecasts commutes with summing on inputs. -/
theorem total_list {ι : Type} (n : Nat) (l : List ι) (f : ι → Word n → Nat) :
    total n (fun w => (l.map (fun j => f j w)).sum) = (l.map (fun j => total n (f j))).sum := by
  induction l with
  | nil => simp [total_const]
  | cons j l ih => simp only [List.map_cons, List.sum_cons, total_add, ih]

theorem transpose (m n : Nat) (f : Word m → Word n → Nat) :
    total m (fun u => total n (f u)) = total n (fun r => total m (fun u => f u r)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change total m (fun u => total n (f (false,u))) +
      total m (fun u => total n (f (true,u))) =
      total n (fun r => total m (fun u => f (false,u) r) + total m (fun u => f (true,u) r))
    rw [total_add, ih, ih]

/-- Solve A v + C = r from the least significant bit, with A odd. -/
def unmix (a c : Nat) : (n : Nat) → Word n → Word n
  | 0, _ => ()
  | n+1, (b,r) =>
    let v := if c % 2 = 0 then b else !b
    (v, unmix a ((c + a * bit v)/2) n r)

theorem unmix_sum (a n : Nat) (c : Nat) (f : Word n → Nat) :
    total n (fun r => f (unmix a c n r)) = total n f := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have h0 := ih ((c + a * bit false)/2) (fun w => f (false,w))
    have h1 := ih ((c + a * bit true)/2) (fun w => f (true,w))
    by_cases hc : c%2 = 0 <;> simp [total, unmix, hc, h0, h1, Nat.add_comm]

def value : (n : Nat) → Word n → Nat
  | 0, _ => 0
  | n+1, (b,r) => bit b + 2 * value n r

theorem lifted_bit (a c : Nat) (ha : a%2 = 1) (b : Bool) :
    (c + a * bit (if c%2 = 0 then b else !b)) % 2 = bit b := by
  cases b <;> by_cases hc : c%2 = 0 <;> simp [hc, bit] <;> omega

theorem unmix_spec (a : Nat) (ha : a%2 = 1) (n c : Nat) (r : Word n) :
    ∃ j : Nat, c + a * value n (unmix a c n r) = value n r + 2^n * j := by
  induction n generalizing c with
  | zero => exact ⟨c, by simp [value]⟩
  | succ n ih =>
    rcases r with ⟨b,rs⟩
    let v := if c%2 = 0 then b else !b
    obtain ⟨j,hj⟩ := ih ((c+a*bit v)/2) rs
    have hbit : (c + a*bit v)%2 = bit b := lifted_bit a c ha b
    have hcol : c + a*bit v = bit b + 2*((c+a*bit v)/2) := by omega
    refine ⟨j, ?_⟩
    change c + a * (bit v + 2 * value n (unmix a ((c+a*bit v)/2) n rs)) =
      bit b + 2 * value n rs + 2^(n+1) * j
    rw [Nat.pow_succ]
    grind

def partner (n : Nat) (u r : Word n) : Word n :=
  unmix (2 * value n u + 1) (value n u) n r

theorem partner_product (n : Nat) (u r : Word n) :
    ∃ j : Nat, (2*value n u+1)*(2*value n (partner n u r)+1) =
      2*value n r+1 + 2^(n+1)*j := by
  obtain ⟨j,h⟩ := unmix_spec (2*value n u+1) (by omega) n (value n u) r
  refine ⟨j, ?_⟩
  unfold partner
  rw [Nat.pow_succ]
  grind

theorem partner_row (a b n : Nat) (u : Word n) :
    total n (fun r => pairWeight a b n u (partner n u r)) = (a+b)^n := by
  unfold partner
  rw [unmix_sum, pair_row]

theorem sum_on_list {ι : Type} (l : List ι) (D : Nat) (v : ι → Nat)
    (h : ∀ x ∈ l, v x = D) : (l.map v).sum = l.length * D := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    rw [h j (by simp), ih (fun x hx => h x (by simp [hx]))]
    omega

/-- Coverage compares a path demand with the sum of weights supplied by a list
of predictors. Each predictor may vary freely with the whole product residue. -/
theorem budget (n a b c D : Nat) (scores : List (Word n → Word n → Nat))
    (col : ∀ f ∈ scores, ∀ r, total n (fun u => f r u) = D)
    (cover : ∀ u r, pairWeight a b n u (partner n u r) ≤
      c * (scores.map (fun f => f r u)).sum) :
    (a+b)^n ≤ c * (scores.length * D) := by
  have hh := total_mono n (f := fun u => total n (fun r => pairWeight a b n u (partner n u r)))
    (g := fun u => total n (fun r => c * (scores.map (fun f => f r u)).sum))
    (fun u => total_mono n (fun r => cover u r))
  rw [transpose n n (fun u r => c * (scores.map (fun f => f r u)).sum)] at hh
  have constant (r : Word n) :
      (scores.map (fun f => total n (fun u => f r u))).sum = scores.length * D := by
    exact sum_on_list scores D _ (fun f hf => col f hf r)
  simp only [partner_row, total_const, total_mul, total_list, constant] at hh
  exact Nat.le_of_mul_le_mul_left hh (Nat.two_pow_pos _)

/-- A fork occurs exactly where the two newly revealed operand bits agree. -/
def aligned : {n : Nat} → Tree n → Word n → Word n → Prop
  | _, .leaf, _, _ => True
  | _, .forced lo hi, (u,us), (v,vs) =>
    u ≠ v ∧ aligned (if u then hi else lo) us vs
  | _, .fork _ lo hi, (u,us), (v,vs) =>
    u = v ∧ aligned (if u then hi else lo) us vs

def mistakes : {n : Nat} → Tree n → Word n → Nat
  | _, .leaf, _ => 0
  | _, .forced lo hi, (u,us) => mistakes (if u then hi else lo) us
  | _, .fork f lo hi, (u,us) =>
    mistakes (if u then hi else lo) us + (if u = f then 0 else 1)

theorem exact_path {n : Nat} (t : Tree n) (u v : Word n) (h : aligned t u v)
    (hm : mistakes t u = 0) : exactWeight t u = pairWeight 2 1 n u v := by
  induction t with
  | leaf => rfl
  | forced lo hi il ir =>
    rcases u with ⟨x,us⟩; rcases v with ⟨y,vs⟩
    cases x <;> cases y <;> simp_all [aligned, mistakes, exactWeight, pairWeight] <;>
      first | rw [il us vs h hm] | rw [ir us vs h hm]
  | fork f lo hi il ir =>
    rcases u with ⟨x,us⟩; rcases v with ⟨y,vs⟩
    cases x <;> cases y <;> cases f <;> simp_all [aligned, mistakes, exactWeight, pairWeight] <;>
      first | rw [il us vs h hm] | rw [ir us vs h hm]

theorem soft_path (d : Nat) {n : Nat} (t : Tree n) (u v : Word n) (h : aligned t u v) :
    softWeight d t u * d^(mistakes t u) = pairWeight (2*d) (d+1) n u v := by
  induction t with
  | leaf => simp [softWeight, mistakes, pairWeight]
  | forced lo hi il ir =>
    rcases u with ⟨x,us⟩; rcases v with ⟨y,vs⟩
    cases x <;> cases y <;> simp_all [aligned, mistakes, softWeight, pairWeight, Nat.mul_assoc] <;>
      first | rw [il us vs h] | rw [ir us vs h]
  | fork f lo hi il ir =>
    rcases u with ⟨x,us⟩; rcases v with ⟨y,vs⟩
    cases x <;> cases y <;> cases f <;> simp_all [aligned, mistakes, softWeight, pairWeight,
      Nat.pow_succ, Nat.mul_assoc] <;> grind

theorem le_sum_entry {ι : Type} (l : List ι) (f : ι → Nat) (i : ι) (h : i ∈ l) :
    f i ≤ (l.map f).sum := by
  induction l with
  | nil => simp at h
  | cons j l ih =>
    obtain h | h := List.mem_cons.mp h
    · subst i; simp
    · have := ih h; simp only [List.map_cons, List.sum_cons]; omega

theorem exact_advice {n : Nat} (alg : List (Word n → Tree n))
    (covers : ∀ u r, ∃ f ∈ alg, aligned (f r) u (partner n u r) ∧ mistakes (f r) u = 0) :
    3^n ≤ alg.length * 2^n := by
  let score := fun (f : Word n → Tree n) (r u : Word n) => exactWeight (f r) u
  have hb := budget n 2 1 1 (2^n) (alg.map score)
  apply (by simpa [score, Function.comp_def] using hb :
    (∀ g ∈ alg.map score, ∀ r, total n (fun u => g r u) = 2^n) →
    (∀ u r, pairWeight 2 1 n u (partner n u r) ≤
      (List.map (fun f => score f r u) alg).sum) → 3^n ≤ alg.length * 2^n)
  · intro g hg r
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hg
    exact exact_mass (f r)
  · intro u r
    obtain ⟨f,hf,ha,hm⟩ := covers u r
    rw [← exact_path (f r) u _ ha hm]
    exact le_sum_entry alg (fun j => score j r u) f hf

theorem error_advice {n : Nat} (d s : Nat) (hd : 0 < d) (alg : List (Word n → Tree n))
    (covers : ∀ u r, ∃ f ∈ alg, aligned (f r) u (partner n u r) ∧ mistakes (f r) u ≤ s) :
    (2*d+(d+1))^n ≤ d^s * (alg.length * (2*(d+1))^n) := by
  let score := fun (f : Word n → Tree n) (r u : Word n) => softWeight d (f r) u
  have hb := budget n (2*d) (d+1) (d^s) ((2*(d+1))^n) (alg.map score)
  apply (by simpa [score, Function.comp_def] using hb :
    (∀ g ∈ alg.map score, ∀ r, total n (fun u => g r u) = (2*(d+1))^n) →
    (∀ u r, pairWeight (2*d) (d+1) n u (partner n u r) ≤ d^s *
      (List.map (fun f => score f r u) alg).sum) → _)
  · intro g hg r
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hg
    exact soft_mass d (f r)
  · intro u r
    obtain ⟨f,hf,ha,hm⟩ := covers u r
    rw [← soft_path d (f r) u _ ha, Nat.mul_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hd hm)
      (le_sum_entry alg (fun j => score j r u) f hf)

theorem bits_exact_1024 : (2:Nat)^(1023+598) < 3^1023 := by decide
theorem bits_eight_1024 : (2:Nat)^535 * 80^8 * 162^1023 < 241^1023 := by decide
theorem bits_32_1024 : (2:Nat)^412 * 20^32 * 42^1023 < 61^1023 := by decide
theorem bits_64_1024 : (2:Nat)^293 * 9^64 * 20^1023 < 28^1023 := by decide

theorem exact_1024_excludes_598 (alg : List (Word 1023 → Tree 1023))
    (size : alg.length ≤ 2^598) :
    ¬ (∀ u r, ∃ f ∈ alg, aligned (f r) u (partner 1023 u r) ∧ mistakes (f r) u = 0) := by
  intro covers
  have h := Nat.le_trans (exact_advice alg covers) (Nat.mul_le_mul_right (2^1023) size)
  have cut : (2:Nat)^598 * 2^1023 < 3^1023 := by
    rw [← Nat.pow_add]
    exact bits_exact_1024
  exact (Nat.not_lt_of_ge h) cut

/-- If z is the integer immediately below the positive quadratic root for a
proposed gap x, error at most B in the gap causes error at most B in z. -/
theorem stable_gap (p q x z B : Int) (hq : 0 < q) (hz : 0 ≤ z) (_hB : 0 ≤ B)
    (lo : p-q-B ≤ x) (hi : x ≤ p-q+B)
    (feasible : z*z ≤ x*z+p*q) (maximal : x*(z+1)+p*q < (z+1)*(z+1)) :
    p-B ≤ z ∧ z ≤ p+B := by
  constructor
  · apply Classical.byContradiction
    intro h
    have h₁ : z+1 ≤ p := by omega
    have h₂ : z+1-x ≤ q := by omega
    have h₃ := Int.mul_le_mul_of_nonneg_left h₂ (show 0 ≤ z+1 by omega)
    have h₄ := Int.mul_le_mul_of_nonneg_right h₁ (show 0 ≤ q by omega)
    grind
  · apply Classical.byContradiction
    intro h
    have h₁ : p < z := by omega
    have h₂ : q ≤ z-x := by omega
    have h₃ := Int.mul_le_mul_of_nonneg_left h₂ hz
    have h₄ := Int.mul_lt_mul_of_pos_right h₁ hq
    grind

/-- All a/b with b ≤ 12 and 1 ≤ a/b ≤ 2 are covered, including repeats. -/
def outsideMenu (n gap radius : Nat) : Bool :=
  (List.range 12).all fun t =>
    let b := t+1
    (List.range (b+1)).all fun j =>
      let a := b+j
      let num := j*j*n
      decide (num < (gap-radius)^2*a*b ∨ (gap+radius+1)^2*a*b ≤ num)

theorem missing_center : 983*1021 = 1003643 ∧ 31^4 ≤ 1003643 ∧ 1003643 < 32^4
    ∧ outsideMenu 1003643 38 31 = true := by decide

theorem uniform_sum_certificate : (14:Nat)^1023 < 2^730 * 12^883 := by decide

end CarryInformation
