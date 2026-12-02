/-!
# Kitty's Cookie Factory — a verified factoring algorithm

This file is plain Lean 4: it uses only the core library (no Mathlib), so
`lean KittyFactoring.lean` or `lake build` checks every proof in a few seconds.

## What is proved here

For the trial-division program `factor` defined below:

* `factor_prime`   every number in `factor n` is prime;
* `factor_prod`    for `n > 0` the numbers in `factor n` multiply back to `n`;
* `factor_sorted`  `factor n` is in non-decreasing order;
* `factor_unique`  `factor` recovers every sorted list of primes from its
                   product, so the answer is the *only* possible one
                   (the Fundamental Theorem of Arithmetic);
* `steps_le_sqrt_add_log2`
                   for `n > 0` the loop runs at most `√n + log₂ n` times;
* `steps_le_self`  in particular at most `n` times;
* `steps_prime`    on a prime `p` the loop runs *exactly* `√p` times.

## What is NOT proved here (and is not known to anybody)

The step bounds are polynomial in the *value* `n`, that is, in the size of `n`
written in unary (one cookie per unit).  They are exponential in the number of
*digits* of `n`: by `steps_prime`, a prime with `2k` digits costs about `10^k`
loop iterations.  Whether integers can be factored in time polynomial in the
number of digits on an ordinary computer is a famous open problem.  Nothing in
this file solves it.
-/

namespace Kitty

/-! ## Specification -/

/-- `p` is prime: it is at least 2 and its only divisors are 1 and itself. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-! ## The program -/

/--
The trial-division loop. `d` is the divisor currently being tried and `n` is
what is still left to factor:

* if `d * d ≤ n` and `d` divides `n`, output `d` and continue with `n / d`;
* if `d * d ≤ n` and `d` does not divide `n`, try `d + 1`;
* otherwise stop; whatever is left (if it is at least 2) is the last factor.
-/
def factorFrom (d n : Nat) : List Nat :=
  if h : 2 ≤ d ∧ d * d ≤ n then
    if n % d = 0 then d :: factorFrom d (n / d)
    else factorFrom (d + 1) n
  else if 2 ≤ n then [n] else []
termination_by n + (n - d)
decreasing_by
  all_goals
    have h2 : 2 * d ≤ d * d := Nat.mul_le_mul_right d h.1
    have h3 : n / d < n := Nat.div_lt_self (by omega) (by omega)
    omega

/-- The prime factors of `n`, smallest first. (`factor 0 = []` and `factor 1 = []`.) -/
def factor (n : Nat) : List Nat := factorFrom 2 n

/--
The cost of the loop: `stepsFrom d n` follows exactly the same recursion as
`factorFrom d n` and counts one step each time the loop test `d * d ≤ n` is
evaluated (so the final, failing test counts too). Each step does a bounded
number of arithmetic operations (`*`, `≤`, `%`, `/`) on numbers that are at
most `n`.
-/
def stepsFrom (d n : Nat) : Nat :=
  if h : 2 ≤ d ∧ d * d ≤ n then
    if n % d = 0 then stepsFrom d (n / d) + 1
    else stepsFrom (d + 1) n + 1
  else 1
termination_by n + (n - d)
decreasing_by
  all_goals
    have h2 : 2 * d ≤ d * d := Nat.mul_le_mul_right d h.1
    have h3 : n / d < n := Nat.div_lt_self (by omega) (by omega)
    omega

/-!
### A loop-shaped step counter for compiled code

`stepsFrom` adds one *after* each recursive call, so running it literally needs
one stack frame per step. The equivalent counter below carries the total in an
accumulator instead, and `@[csimp]` tells the compiler to run it in place of
`stepsFrom` (the equation it is given is proved, not assumed). Every theorem in
this file is still stated and proved about the plain `stepsFrom` above.
-/

/-- `stepsFrom`, written as a loop with an accumulator. -/
def stepsFromAcc (d n acc : Nat) : Nat :=
  if h : 2 ≤ d ∧ d * d ≤ n then
    if n % d = 0 then stepsFromAcc d (n / d) (acc + 1)
    else stepsFromAcc (d + 1) n (acc + 1)
  else acc + 1
termination_by n + (n - d)
decreasing_by
  all_goals
    have h2 : 2 * d ≤ d * d := Nat.mul_le_mul_right d h.1
    have h3 : n / d < n := Nat.div_lt_self (by omega) (by omega)
    omega

theorem stepsFromAcc_eq (d n acc : Nat) : stepsFromAcc d n acc = stepsFrom d n + acc := by
  fun_induction stepsFrom d n generalizing acc with
  | case1 d n h hdvd ih =>
    rw [stepsFromAcc]
    simp [h, hdvd, ih]
    omega
  | case2 d n h hdvd ih =>
    rw [stepsFromAcc]
    simp [h, hdvd, ih]
    omega
  | case3 d n h =>
    rw [stepsFromAcc]
    simp [h]
    omega

/-- The loop, started with an empty counter. -/
def stepsFromLoop (d n : Nat) : Nat := stepsFromAcc d n 0

@[csimp] theorem stepsFrom_eq_stepsFromLoop : @stepsFrom = @stepsFromLoop := by
  funext d n
  rw [stepsFromLoop, stepsFromAcc_eq, Nat.add_zero]

/-- The number of loop steps `factor n` takes. -/
def steps (n : Nat) : Nat := stepsFrom 2 n

/--
The same loop written once more, this time carrying its own step counter.
`run_eq` below shows that it returns precisely `factorFrom` and `stepsFrom`,
so the two definitions above really are "the program" and "its cost".
-/
def run (d n : Nat) : List Nat × Nat :=
  if h : 2 ≤ d ∧ d * d ≤ n then
    if n % d = 0 then
      let rest := run d (n / d)
      (d :: rest.1, rest.2 + 1)
    else
      let rest := run (d + 1) n
      (rest.1, rest.2 + 1)
  else (if 2 ≤ n then [n] else [], 1)
termination_by n + (n - d)
decreasing_by
  all_goals
    have h2 : 2 * d ≤ d * d := Nat.mul_le_mul_right d h.1
    have h3 : n / d < n := Nat.div_lt_self (by omega) (by omega)
    omega

theorem run_eq (d n : Nat) : run d n = (factorFrom d n, stepsFrom d n) := by
  fun_induction factorFrom d n with
  | case1 d n h hdvd ih =>
    rw [run, stepsFrom]
    simp [h, hdvd, ih]
  | case2 d n h hdvd ih =>
    rw [run, stepsFrom]
    simp [h, hdvd, ih]
  | case3 d n h h2 =>
    rw [run, stepsFrom]
    simp [h, h2]
  | case4 d n h h2 =>
    rw [run, stepsFrom]
    simp [h, h2]

/-! ## Correctness -/

/-- The loop invariant: every divisor `e ≥ 2` of `n` is at least `d`. -/
def NoDivisorBelow (d n : Nat) : Prop :=
  ∀ e : Nat, 2 ≤ e → e ∣ n → d ≤ e

theorem noDivisorBelow_two (n : Nat) : NoDivisorBelow 2 n :=
  fun _ he _ => he

/-- The invariant survives dividing out `d`. -/
theorem NoDivisorBelow.div {d n : Nat} (h : NoDivisorBelow d n) (hdn : d ∣ n) :
    NoDivisorBelow d (n / d) :=
  fun e he hen => h e he (Nat.dvd_trans hen (Nat.div_dvd_of_dvd hdn))

/-- The invariant survives moving on to `d + 1` when `d` does not divide `n`. -/
theorem NoDivisorBelow.succ {d n : Nat} (h : NoDivisorBelow d n) (hnd : ¬n % d = 0) :
    NoDivisorBelow (d + 1) n := by
  intro e he hen
  have hde : d ≤ e := h e he hen
  have hne : e ≠ d := fun heq => hnd (Nat.mod_eq_zero_of_dvd (heq ▸ hen))
  omega

/-- A number `n ≥ 2` with no divisor in `[2, d)` and `n < d * d` is prime. -/
theorem isPrime_of_noDivisorBelow {d n : Nat} (h2 : 2 ≤ n) (hinv : NoDivisorBelow d n)
    (hlt : n < d * d) : IsPrime n := by
  refine ⟨h2, fun e he => ?_⟩
  obtain ⟨f, hf⟩ := he
  by_cases he1 : e = 1
  · exact Or.inl he1
  · by_cases hf1 : f = 1
    · right
      rw [hf, hf1, Nat.mul_one]
    · exfalso
      have he0 : e ≠ 0 := by
        intro h0
        rw [h0, Nat.zero_mul] at hf
        omega
      have hf0 : f ≠ 0 := by
        intro h0
        rw [h0, Nat.mul_zero] at hf
        omega
      have hde : d ≤ e := hinv e (by omega) ⟨f, hf⟩
      have hdf : d ≤ f := hinv f (by omega) ⟨e, by rw [hf, Nat.mul_comm]⟩
      have hmul : d * d ≤ e * f := Nat.mul_le_mul hde hdf
      omega

/-- A divisor `d ≥ 2` of `n` below which `n` has no divisor is prime. -/
theorem isPrime_of_dvd_of_noDivisorBelow {d n : Nat} (hd : 2 ≤ d) (hdn : d ∣ n)
    (hinv : NoDivisorBelow d n) : IsPrime d := by
  refine ⟨hd, fun e he => ?_⟩
  have hepos : 0 < e := Nat.pos_of_dvd_of_pos he (by omega)
  have hele : e ≤ d := Nat.le_of_dvd (by omega) he
  by_cases h2 : 2 ≤ e
  · have hde : d ≤ e := hinv e h2 (Nat.dvd_trans he hdn)
    right
    omega
  · left
    omega

theorem factorFrom_prime (d n : Nat) (hd : 2 ≤ d) (hinv : NoDivisorBelow d n) :
    ∀ p ∈ factorFrom d n, IsPrime p := by
  fun_induction factorFrom d n with
  | case1 d n h hdvd ih =>
    have hdn : d ∣ n := Nat.dvd_of_mod_eq_zero hdvd
    intro p hp
    rcases List.mem_cons.mp hp with hpd | hp
    · rw [hpd]
      exact isPrime_of_dvd_of_noDivisorBelow hd hdn hinv
    · exact ih hd (hinv.div hdn) p hp
  | case2 d n h hdvd ih =>
    exact ih (by omega) (hinv.succ hdvd)
  | case3 d n h h2 =>
    intro p hp
    have hpn : p = n := by simpa using hp
    rw [hpn]
    have hlt : n < d * d := by
      rcases Nat.lt_or_ge n (d * d) with hlt | hge
      · exact hlt
      · exact absurd ⟨hd, hge⟩ h
    exact isPrime_of_noDivisorBelow h2 hinv hlt
  | case4 d n h h2 =>
    intro p hp
    simp at hp

theorem factorFrom_prod (d n : Nat) (hn : 0 < n) : (factorFrom d n).prod = n := by
  fun_induction factorFrom d n with
  | case1 d n h hdvd ih =>
    have hdn : d ∣ n := Nat.dvd_of_mod_eq_zero hdvd
    have h2d : 2 * d ≤ d * d := Nat.mul_le_mul_right d h.1
    have hpos : 0 < n / d := Nat.div_pos (by omega) (by omega)
    rw [List.prod_cons, ih hpos, Nat.mul_div_cancel' hdn]
  | case2 d n h hdvd ih =>
    exact ih hn
  | case3 d n h h2 =>
    simp
  | case4 d n h h2 =>
    simp
    omega

theorem factorFrom_ge (d n : Nat) (hd : 2 ≤ d) (hinv : NoDivisorBelow d n) :
    ∀ p ∈ factorFrom d n, d ≤ p := by
  fun_induction factorFrom d n with
  | case1 d n h hdvd ih =>
    have hdn : d ∣ n := Nat.dvd_of_mod_eq_zero hdvd
    intro p hp
    rcases List.mem_cons.mp hp with hpd | hp
    · omega
    · exact ih hd (hinv.div hdn) p hp
  | case2 d n h hdvd ih =>
    intro p hp
    have hle : d + 1 ≤ p := ih (by omega) (hinv.succ hdvd) p hp
    omega
  | case3 d n h h2 =>
    intro p hp
    have hpn : p = n := by simpa using hp
    have hdn : d ≤ n := hinv n h2 (Nat.dvd_refl n)
    omega
  | case4 d n h h2 =>
    intro p hp
    simp at hp

theorem factorFrom_sorted (d n : Nat) (hd : 2 ≤ d) (hinv : NoDivisorBelow d n) :
    (factorFrom d n).Pairwise (· ≤ ·) := by
  fun_induction factorFrom d n with
  | case1 d n h hdvd ih =>
    have hdn : d ∣ n := Nat.dvd_of_mod_eq_zero hdvd
    exact List.pairwise_cons.mpr
      ⟨factorFrom_ge d (n / d) hd (hinv.div hdn), ih hd (hinv.div hdn)⟩
  | case2 d n h hdvd ih =>
    exact ih (by omega) (hinv.succ hdvd)
  | case3 d n h h2 =>
    exact List.pairwise_singleton _ _
  | case4 d n h h2 =>
    exact List.Pairwise.nil

/-- **Every number `factor` outputs is prime.** -/
theorem factor_prime (n : Nat) : ∀ p ∈ factor n, IsPrime p :=
  factorFrom_prime 2 n (Nat.le_refl 2) (noDivisorBelow_two n)

/-- **The outputs multiply back to the input.** -/
theorem factor_prod {n : Nat} (hn : 0 < n) : (factor n).prod = n :=
  factorFrom_prod 2 n hn

/-- **The outputs come smallest first.** -/
theorem factor_sorted (n : Nat) : (factor n).Pairwise (· ≤ ·) :=
  factorFrom_sorted 2 n (Nat.le_refl 2) (noDivisorBelow_two n)

/-! ## Uniqueness: the Fundamental Theorem of Arithmetic -/

/-- Euclid's lemma: a prime dividing a product divides one of the two factors. -/
theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases hpa : p ∣ a
  · exact Or.inl hpa
  · right
    have hcop : Nat.Coprime p a := by
      rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | h1
      · exact h1
      · exfalso
        have hga : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
        rw [h1] at hga
        exact hpa hga
    exact hcop.dvd_of_dvd_mul_left h

/-- A product of primes is positive. -/
theorem prod_pos_of_primes : ∀ l : List Nat, (∀ q ∈ l, IsPrime q) → 0 < l.prod
  | [], _ => by simp
  | q :: l, hl => by
    rw [List.prod_cons]
    have hq : 2 ≤ q := (hl q (List.mem_cons_self ..)).1
    exact Nat.mul_pos (by omega)
      (prod_pos_of_primes l (fun r hr => hl r (List.mem_cons_of_mem _ hr)))

/-- A prime dividing a product of primes is one of them. -/
theorem IsPrime.mem_of_dvd_prod {p : Nat} (hp : IsPrime p) :
    ∀ l : List Nat, (∀ q ∈ l, IsPrime q) → p ∣ l.prod → p ∈ l
  | [], _, h => by
    exfalso
    rw [List.prod_nil] at h
    have hle : p ≤ 1 := Nat.le_of_dvd (by omega) h
    have h2 : 2 ≤ p := hp.1
    omega
  | q :: l, hl, h => by
    rw [List.prod_cons] at h
    rcases hp.dvd_mul h with h1 | h1
    · rcases (hl q (List.mem_cons_self ..)).2 p h1 with h2 | h2
      · exfalso
        have h3 : 2 ≤ p := hp.1
        omega
      · rw [h2]
        exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _
        (hp.mem_of_dvd_prod l (fun r hr => hl r (List.mem_cons_of_mem _ hr)) h1)

/-- The first element of a sorted list is below every element of the list. -/
theorem head_le_of_mem {q x : Nat} {l : List Nat} (hs : (q :: l).Pairwise (· ≤ ·))
    (hx : x ∈ q :: l) : q ≤ x := by
  rcases List.mem_cons.mp hx with hxq | hxl
  · omega
  · exact (List.pairwise_cons.mp hs).1 x hxl

/-- Two sorted lists of primes with the same product are the same list. -/
theorem sorted_primes_unique :
    ∀ l₁ l₂ : List Nat, (∀ p ∈ l₁, IsPrime p) → (∀ p ∈ l₂, IsPrime p) →
      l₁.Pairwise (· ≤ ·) → l₂.Pairwise (· ≤ ·) → l₁.prod = l₂.prod → l₁ = l₂
  | [], [], _, _, _, _, _ => rfl
  | [], q :: l₂, _, h₂, _, _, h => by
    exfalso
    have hq : IsPrime q := h₂ q (List.mem_cons_self ..)
    have hdvd : q ∣ ([] : List Nat).prod := by
      rw [h, List.prod_cons]
      exact Nat.dvd_mul_right q l₂.prod
    have hmem : q ∈ ([] : List Nat) := hq.mem_of_dvd_prod [] (by simp) hdvd
    simp at hmem
  | p :: l₁, [], h₁, _, _, _, h => by
    exfalso
    have hp : IsPrime p := h₁ p (List.mem_cons_self ..)
    have hdvd : p ∣ ([] : List Nat).prod := by
      rw [← h, List.prod_cons]
      exact Nat.dvd_mul_right p l₁.prod
    have hmem : p ∈ ([] : List Nat) := hp.mem_of_dvd_prod [] (by simp) hdvd
    simp at hmem
  | p :: l₁, q :: l₂, h₁, h₂, s₁, s₂, h => by
    have hp : IsPrime p := h₁ p (List.mem_cons_self ..)
    have hq : IsPrime q := h₂ q (List.mem_cons_self ..)
    have hpmem : p ∈ q :: l₂ := by
      apply hp.mem_of_dvd_prod (q :: l₂) h₂
      rw [← h, List.prod_cons]
      exact Nat.dvd_mul_right p l₁.prod
    have hqmem : q ∈ p :: l₁ := by
      apply hq.mem_of_dvd_prod (p :: l₁) h₁
      rw [h, List.prod_cons]
      exact Nat.dvd_mul_right q l₂.prod
    have hqp : q ≤ p := head_le_of_mem s₂ hpmem
    have hpq : p ≤ q := head_le_of_mem s₁ hqmem
    have hpq' : p = q := by omega
    subst hpq'
    have hprod : l₁.prod = l₂.prod := by
      rw [List.prod_cons, List.prod_cons] at h
      exact Nat.eq_of_mul_eq_mul_left (by have := hp.1; omega) h
    have htail : l₁ = l₂ :=
      sorted_primes_unique l₁ l₂
        (fun r hr => h₁ r (List.mem_cons_of_mem _ hr))
        (fun r hr => h₂ r (List.mem_cons_of_mem _ hr))
        (List.pairwise_cons.mp s₁).2 (List.pairwise_cons.mp s₂).2 hprod
    rw [htail]

/--
**The answer is the only possible one.** Take any list of primes written
smallest first; `factor` applied to its product gives that very list back.
-/
theorem factor_unique {l : List Nat} (hprime : ∀ p ∈ l, IsPrime p)
    (hsorted : l.Pairwise (· ≤ ·)) : factor l.prod = l :=
  sorted_primes_unique (factor l.prod) l (factor_prime l.prod) hprime
    (factor_sorted l.prod) hsorted (factor_prod (prod_pos_of_primes l hprime))

/-! ## How many steps does it take? -/

/--
The general upper bound. If `a` is at least `√n` and `b` is at least `log₂ n`,
then from candidate `d` the loop makes at most `(a + 1 - d) + b + 1` steps:
`d` can be bumped only while `d ≤ a`, and each division at least halves `n`.
-/
theorem stepsFrom_le (d n a b : Nat) (ha : n < (a + 1) * (a + 1)) (hb : n < 2 ^ (b + 1)) :
    stepsFrom d n ≤ (a + 1 - d) + b + 1 := by
  fun_induction stepsFrom d n generalizing b with
  | case1 d n h hdvd ih =>
    have h2d : 2 * d ≤ d * d := Nat.mul_le_mul_right d h.1
    cases b with
    | zero =>
      simp at hb
      omega
    | succ b =>
      have hdiv : n / d < 2 ^ (b + 1) := by
        apply Nat.div_lt_of_lt_mul
        have hpow : 2 ^ (b + 1 + 1) = 2 * 2 ^ (b + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm]
        have hmul : 2 * 2 ^ (b + 1) ≤ d * 2 ^ (b + 1) := Nat.mul_le_mul_right _ h.1
        omega
      have hle : n / d < (a + 1) * (a + 1) := Nat.lt_of_le_of_lt (Nat.div_le_self n d) ha
      have hih := ih b hle hdiv
      omega
  | case2 d n h hdvd ih =>
    have hih := ih b ha hb
    have hda : d ≤ a := by
      rcases Nat.lt_or_ge a d with hlt | hge
      · have hsq : (a + 1) * (a + 1) ≤ d * d := Nat.mul_le_mul hlt hlt
        omega
      · exact hge
    omega
  | case3 d n h =>
    omega

/-- **Upper bound.** For `n > 0`, `factor n` takes at most `√n + log₂ n` loop steps. -/
theorem steps_le_sqrt_add_log2 {n : Nat} (hn : 0 < n) : steps n ≤ n.sqrt + n.log2 := by
  have ha : n < (n.sqrt + 1) * (n.sqrt + 1) := Nat.lt_succ_sqrt n
  have hb : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  have h := stepsFrom_le 2 n n.sqrt n.log2 ha hb
  have hs : 1 ≤ n.sqrt := by
    rcases Nat.eq_zero_or_pos n.sqrt with h0 | hpos
    · rw [h0] at ha
      omega
    · exact hpos
  unfold steps
  omega

/-- A cruder bound proved directly: from `d ≤ n + 1` the loop makes at most `n + 2 - d` steps. -/
theorem stepsFrom_add_le (d n : Nat) (hdn : d ≤ n + 1) : stepsFrom d n + d ≤ n + 2 := by
  fun_induction stepsFrom d n with
  | case1 d n h hdvd ih =>
    have h2d : 2 * d ≤ d * d := Nat.mul_le_mul_right d h.1
    have hge : d ≤ n / d := (Nat.le_div_iff_mul_le (by omega)).mpr h.2
    have hlt : n / d < n := Nat.div_lt_self (by omega) (by omega)
    have hih := ih (by omega)
    omega
  | case2 d n h hdvd ih =>
    have h2d : 2 * d ≤ d * d := Nat.mul_le_mul_right d h.1
    have hih := ih (by omega)
    omega
  | case3 d n h =>
    omega

/-- **Never more steps than cookies.** For `n > 0`, `factor n` takes at most `n` loop steps. -/
theorem steps_le_self {n : Nat} (hn : 0 < n) : steps n ≤ n := by
  have h := stepsFrom_add_le 2 n (by omega)
  unfold steps
  omega

/-- On a prime, the loop never finds a divisor, so it must walk all the way up to `√p`. -/
theorem le_stepsFrom_of_prime {p : Nat} (hp : IsPrime p) (d a : Nat) (hd : 2 ≤ d)
    (ha : a * a ≤ p) : a + 2 ≤ stepsFrom d p + d := by
  fun_induction stepsFrom d p with
  | case1 d p h hdvd ih =>
    exfalso
    have hdp : d ∣ p := Nat.dvd_of_mod_eq_zero hdvd
    have h2d : 2 * d ≤ d * d := Nat.mul_le_mul_right d h.1
    rcases hp.2 d hdp with h1 | h1 <;> omega
  | case2 d p h hdvd ih =>
    have hih := ih hp (by omega) ha
    omega
  | case3 d p h =>
    have hlt : p < d * d := by
      rcases Nat.lt_or_ge p (d * d) with hlt | hge
      · exact hlt
      · exact absurd ⟨hd, hge⟩ h
    have had : a < d := by
      rcases Nat.lt_or_ge a d with hlt' | hge
      · exact hlt'
      · have hsq : d * d ≤ a * a := Nat.mul_le_mul hge hge
        omega
    omega

/-- On a prime, the loop also never divides, so it stops as soon as `d` passes `√p`. -/
theorem stepsFrom_le_of_prime {p : Nat} (hp : IsPrime p) (d a : Nat) (hd : 2 ≤ d)
    (hda : d ≤ a + 1) (ha : p < (a + 1) * (a + 1)) : stepsFrom d p + d ≤ a + 2 := by
  fun_induction stepsFrom d p with
  | case1 d p h hdvd ih =>
    exfalso
    have hdp : d ∣ p := Nat.dvd_of_mod_eq_zero hdvd
    have h2d : 2 * d ≤ d * d := Nat.mul_le_mul_right d h.1
    rcases hp.2 d hdp with h1 | h1 <;> omega
  | case2 d p h hdvd ih =>
    have hda' : d ≤ a := by
      rcases Nat.lt_or_ge a d with hlt | hge
      · have hsq : (a + 1) * (a + 1) ≤ d * d := Nat.mul_le_mul hlt hlt
        omega
      · exact hge
    have hih := ih hp (by omega) (by omega) ha
    omega
  | case3 d p h =>
    omega

/--
**Exact cost on primes — the honest part.** On a prime `p`, `factor p` takes
exactly `√p` loop steps. A prime with `2k` digits therefore costs about `10^k`
steps: this program is *not* polynomial in the number of digits.
-/
theorem steps_prime {p : Nat} (hp : IsPrime p) : steps p = p.sqrt := by
  have h2 : 2 ≤ p := hp.1
  have hlo := le_stepsFrom_of_prime hp 2 p.sqrt (Nat.le_refl 2) (Nat.sqrt_le p)
  have ha : p < (p.sqrt + 1) * (p.sqrt + 1) := Nat.lt_succ_sqrt p
  have hs : 1 ≤ p.sqrt := by
    rcases Nat.eq_zero_or_pos p.sqrt with h0 | hpos
    · rw [h0] at ha
      omega
    · exact hpos
  have hhi := stepsFrom_le_of_prime hp 2 p.sqrt (Nat.le_refl 2) (by omega) ha
  unfold steps
  omega

/-! ## A few concrete runs (checked when this file is compiled) -/

#guard factor 0 == []
#guard factor 1 == []
#guard factor 2 == [2]
#guard factor 12 == [2, 2, 3]
#guard factor 97 == [97]
#guard factor 360 == [2, 2, 2, 3, 3, 5]
#guard factor 1001 == [7, 11, 13]
#guard factor 65536 == [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
#guard factor 1000000007 == [1000000007]
#guard factor 600851475143 == [71, 839, 1471, 6857]
#guard steps 97 == 9
#guard steps 360 == 7
#guard steps 1000000007 == 31622
#guard run 2 360 == ([2, 2, 2, 3, 3, 5], 7)

end Kitty

/-! ## Axiom audit

Lean prints the axioms each theorem depends on. Only Lean's three standard
axioms may appear; in particular `sorryAx` (an unfinished proof) must not.
-/

#print axioms Kitty.factor_prime
#print axioms Kitty.factor_prod
#print axioms Kitty.factor_sorted
#print axioms Kitty.factor_unique
#print axioms Kitty.steps_le_sqrt_add_log2
#print axioms Kitty.steps_le_self
#print axioms Kitty.steps_prime
#print axioms Kitty.run_eq
