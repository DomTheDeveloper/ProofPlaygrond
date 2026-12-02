import Budget.Mixed

namespace Budget.Checker

abbrev Poly := List ℤ

def plus : Poly → Poly → Poly
  | [],b => b
  | a,[] => a
  | x::xs,y::ys => (x+y)::plus xs ys

def scale (k : ℤ) (a : Poly) := a.map (k*·)

def times : Poly → Poly → Poly
  | [],_ => []
  | x::xs,b => plus (scale x b) (0::times xs b)

def powP (a : Poly) : ℕ → Poly
  | 0 => [1]
  | n+1 => times (powP a n) a

def shift (n : ℕ) (a : Poly) := List.replicate n 0 ++ a

theorem plus_eval (x : ℤ) (a b : Poly) :
    eval x (plus a b)=eval x a+eval x b := by
  induction a generalizing b with
  | nil => simp [plus,eval]
  | cons c cs ih =>
    cases b with
    | nil => simp [plus,eval]
    | cons d ds => simp only [plus,eval,ih]; ring

theorem scale_eval (x k : ℤ) (a : Poly) : eval x (scale k a)=k*eval x a := by
  induction a with
  | nil => simp [scale,eval]
  | cons c cs ih =>
    change k*c+x*eval x (scale k cs)=k*(c+x*eval x cs)
    rw [ih]; ring

theorem times_eval (x : ℤ) (a b : Poly) : eval x (times a b)=eval x a*eval x b := by
  induction a with
  | nil => simp [times,eval]
  | cons c cs ih =>
    rw [times,plus_eval,scale_eval]
    simp only [eval,zero_add,ih]; ring

theorem pow_eval (x : ℤ) (a : Poly) (n : ℕ) : eval x (powP a n)=(eval x a)^n := by
  induction n with
  | zero => simp [powP,eval]
  | succ n ih => rw [powP,times_eval,ih,pow_succ]

theorem shift_eval (x : ℤ) (n : ℕ) (a : Poly) : eval x (shift n a)=eval x a*x^n := by
  induction n with
  | zero => simp [shift]
  | succ n ih =>
    change eval x (List.replicate (n+1) 0 ++ a) = _
    rw [List.replicate_succ,List.cons_append]
    change 0+x*eval x (shift n a) = _
    rw [ih,pow_succ]; ring

def congruent (m : ℤ) (a b : Poly) :=
  (plus a (scale (-1) b)).all (fun c => decide (m∣c))

private theorem coeff_dvd (m x : ℤ) (cs : Poly) (h : ∀ c∈cs, m∣c) : m∣eval x cs := by
  induction cs with
  | nil => simp [eval]
  | cons c cs ih =>
    exact dvd_add (h c (by simp)) (dvd_mul_of_dvd_right (ih (fun a ha => h a (by simp [ha]))) x)

theorem congruent_sound (m x : ℤ) (a b : Poly) (h : congruent m a b=true) :
    m∣eval x a-eval x b := by
  have he : ∀ c∈plus a (scale (-1) b), m∣c := by simpa [congruent] using h
  simpa [plus_eval,scale_eval,sub_eq_add_neg] using coeff_dvd m x _ he

structure Row where
  j : ℕ
  a : ℕ
  b : ℕ
  combination : ℤ
  lift : Poly

def valid (N M : ℤ) (s t : ℕ) (g f : Poly) (r : Row) : Bool :=
  decide (r.a≤s ∧ r.b≤t) &&
  congruent (N^r.a) r.lift (shift (r.j-r.a) (powP g r.a)) &&
  congruent (M^r.b) r.lift (shift (r.j-2*r.b) (powP f r.b))

def term (N M : ℤ) (s t : ℕ) (r : Row) : Poly :=
  scale (r.combination*(N^(s-r.a)*M^(t-r.b))) r.lift

def assemble (N M : ℤ) (s t : ℕ) : List Row → Poly
  | [] => []
  | r::rs => plus (term N M s t r) (assemble N M s t rs)

/-- A certificate verifies symbolically for every candidate sharing the specified divisors. -/
theorem checker_dvd {N M p A x : ℤ} (s t : ℕ) (g f : Poly) (rs : List Row)
    (pn : p∣N) (am : A∣M) (cop : IsCoprime p A) (pg : p∣eval x g) (af : A∣eval x f)
    (allvalid : rs.all (valid N M s t g f)=true) :
    p^s*A^t ∣ eval x (assemble N M s t rs) := by
  induction rs with
  | nil => simp [assemble,eval]
  | cons r rs ih =>
    have av : valid N M s t g f r=true ∧ rs.all (valid N M s t g f)=true := by simpa using allvalid
    obtain ⟨vr,vt⟩ := av
    obtain ⟨⟨hs,ht⟩,h₁,h₂⟩ : (r.a≤s ∧ r.b≤t) ∧
        congruent (N^r.a) r.lift (shift (r.j-r.a) (powP g r.a))=true ∧
        congruent (M^r.b) r.lift (shift (r.j-2*r.b) (powP f r.b))=true := by
      simpa [valid,and_assoc] using vr
    have c₁ := congruent_sound _ x _ _ h₁
    have c₂ := congruent_sound _ x _ _ h₂
    rw [shift_eval,pow_eval] at c₁ c₂
    have d := mixed_row pn am pg af cop hs ht c₁ c₂
    rw [assemble,plus_eval,term,scale_eval,mul_assoc]
    exact dvd_add (dvd_mul_of_dvd_right d r.combination) (ih vt)

theorem checker_root {N M p A x : ℤ} {X : ℕ} (s t : ℕ) (g f : Poly) (rs : List Row)
    (pn : p∣N) (am : A∣M) (cop : IsCoprime p A) (pg : p∣eval x g) (af : A∣eval x f)
    (allvalid : rs.all (valid N M s t g f)=true) (radius : x.natAbs≤X)
    (size : weight X (assemble N M s t rs)<(p^s*A^t).natAbs) :
    eval x (assemble N M s t rs)=0 :=
  short_zero _ radius (checker_dvd s t g f rs pn am cop pg af allvalid) size

end Budget.Checker
