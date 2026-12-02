import Std

/-!
# Boolean structure behind the modular-partner degree theorem
Research proof by Dom the Developer.

`Poly n` is a complete squarefree ANF coefficient tree, not an arithmetic
polynomial modulo 2^n. `rank` is zero for the zero polynomial and one plus
algebraic degree otherwise. The abstract growth theorems below check the
ANF induction; they do not by themselves connect the modular partner's
bit extraction to these coefficient trees.
-/
set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace ReverseRoutes.Degree

inductive Poly : Nat → Type where
  | atom (b : Bool) : Poly 0
  | split {n : Nat} (without withLast : Poly n) : Poly (n+1)
  deriving Repr, DecidableEq

def bump (r : Nat) : Nat := if r=0 then 0 else r+1

def rank : Poly n → Nat
  | .atom b => if b then 1 else 0
  | .split p q => max (rank p) (bump (rank q))

def top : Poly n → Bool
  | .atom b => b
  | .split _ q => top q

def complement : Poly n → Poly n
  | .atom b => .atom (!b)
  | .split p q => .split (complement p) q

theorem rank_bound (p : Poly n) : rank p ≤ n+1 := by
  induction p with
  | atom b => cases b <;> decide
  | @split n p q hp hq =>
    simp only [rank, bump]
    split <;> omega

theorem top_zero_rank_bound (p : Poly n) (h : top p = false) : rank p ≤ n := by
  induction p with
  | atom b => cases b <;> simp_all [top,rank]
  | @split n p q hp hq =>
    have hq' := hq h
    have hp' := rank_bound p
    simp only [rank,bump]
    split <;> omega

theorem complement_involutive (p : Poly n) : complement (complement p)=p := by
  induction p with
  | atom b => cases b <;> rfl
  | split p q hp _ => simp only [complement,hp]

theorem rank_complement_le (p : Poly n) : rank (complement p) ≤ max 1 (rank p) := by
  induction p with
  | atom b => cases b <;> decide
  | split p q hp _ => simp only [complement,rank]; omega

theorem rank_complement_eq (p : Poly n) (h : 2 ≤ rank p) :
    rank (complement p)=rank p := by
  have h1 := rank_complement_le p
  have h2 := rank_complement_le (complement p)
  rw [complement_involutive] at h2
  omega

theorem rank_split_complement (a h : Poly n) (hh : 2 ≤ rank h) :
    rank (.split a (complement h)) = max (rank a) (rank h+1) := by
  simp only [rank,rank_complement_eq h hh,bump]
  split <;> omega

/-- The invariant-remainder cancellation is uniform over any domain. -/
theorem invariant_remainder {α : Type} (T : α → α) (B A : α → Bool)
    (hB : ∀ v, B (T v)=B v)
    (hFull : ∀ v t,
      (A (T v) ^^ ((t ^^ B v) && !(B (T v)))) =
      (A v ^^ (t && !(B v)))) :
    ∀ v, A (T v)=A v := by
  intro v
  have h := hFull v false
  rw [hB] at h
  cases hBv : B v <;> simpa [hBv] using h

/-- Exact class-I growth for genuine squarefree ANF coefficient trees. -/
theorem even_parameter_growth
    (H : (n : Nat) → Poly n) (A : (n : Nat) → Poly n)
    (hRec : ∀ n, H (n+1)=.split (A n) (complement (H n)))
    (hBase : rank (H 1)=2) :
    ∀ t, rank (H (t+1))=t+2 := by
  intro t
  induction t with
  | zero => exact hBase
  | succ t ih =>
    rw [show t+1+1=(t+1)+1 from rfl,hRec]
    rw [rank_split_complement (A (t+1)) (H (t+1)) (by omega),ih]
    have ha := rank_bound (A (t+1))
    omega

/-- Exact class-II growth; top coefficient zero encodes even truth-table weight. -/
theorem delayed_once_growth
    (H : (n : Nat) → Poly n) (A : (n : Nat) → Poly n)
    (hRec : ∀ n, H (n+1)=.split (A n) (complement (H n)))
    (hEven : ∀ n, 1 ≤ n → top (A n)=false)
    (hBase : rank (H 2)=2) :
    ∀ t, rank (H (t+2))=t+2 := by
  intro t
  induction t with
  | zero => exact hBase
  | succ t ih =>
    rw [show t+1+2=(t+2)+1 by omega,hRec]
    rw [rank_split_complement (A (t+2)) (H (t+2)) (by omega),ih]
    have ha := top_zero_rank_bound (A (t+2)) (hEven _ (by omega))
    omega

/-- Exact class-III growth with its constant small-width cases kept in the base. -/
theorem delayed_twice_growth
    (H : (n : Nat) → Poly n) (A : (n : Nat) → Poly n)
    (hRec : ∀ n, H (n+1)=.split (A n) (complement (H n)))
    (hEven : ∀ n, 1 ≤ n → top (A n)=false)
    (hBase : rank (H 3)=2) :
    ∀ t, rank (H (t+3))=t+2 := by
  intro t
  induction t with
  | zero => exact hBase
  | succ t ih =>
    rw [show t+1+3=(t+3)+1 by omega,hRec]
    rw [rank_split_complement (A (t+3)) (H (t+3)) (by omega),ih]
    have ha := top_zero_rank_bound (A (t+3)) (hEven _ (by omega))
    omega

#print axioms invariant_remainder
#print axioms even_parameter_growth
#print axioms delayed_once_growth
#print axioms delayed_twice_growth


/-! Explicit truth-table semantics and the ANF transform. -/
def Cube : Nat → Type
  | 0 => Unit
  | n+1 => Cube n × Bool

def eval : {n : Nat} → Poly n → Cube n → Bool
  | 0, .atom b, _ => b
  | _+1, .split p q, (v,t) => eval p v ^^ (t && eval q v)

def anf : (n : Nat) → (Cube n → Bool) → Poly n
  | 0, f => .atom (f ())
  | n+1, f => .split (anf n (fun v => f (v,false)))
      (anf n (fun v => f (v,false) ^^ f (v,true)))

theorem eval_anf (n : Nat) (f : Cube n → Bool) : eval (anf n f)=f := by
  induction n with
  | zero => funext x; cases x; rfl
  | succ n ih =>
    funext x
    rcases x with ⟨v,t⟩
    simp only [anf,eval,ih]
    cases t <;> cases h0 : f (v,false) <;> cases h1 : f (v,true) <;> decide

theorem anf_eval (p : Poly n) : anf n (eval p)=p := by
  induction p with
  | atom b => rfl
  | split p q hp hq =>
    have h0 : (fun v => eval (.split p q) (v,false))=eval p := by
      funext v; simp [eval]
    have h1 : (fun v => eval (.split p q) (v,false) ^^ eval (.split p q) (v,true))=eval q := by
      funext v
      simp only [eval,Bool.false_and,Bool.xor_false,Bool.true_and]
      cases h0 : eval p v <;> cases h1 : eval q v <;> decide
    simp only [anf,h0,h1,hp,hq]

theorem eval_injective (p q : Poly n) (h : eval p=eval q) : p=q := by
  have hh := congrArg (anf n) h
  simpa only [anf_eval] using hh

theorem eval_complement (p : Poly n) : eval (complement p)=fun x => !(eval p x) := by
  induction p with
  | atom b => rfl
  | split p q hp _ =>
    funext x
    rcases x with ⟨v,t⟩
    simp only [complement,eval,hp]
    cases ht : t <;> cases h0 : eval p v <;> cases h1 : eval q v <;> decide

theorem anf_complement (f : Cube n → Bool) :
    anf n (fun v => !(f v)) = complement (anf n f) := by
  apply eval_injective
  rw [eval_anf,eval_complement,eval_anf]

theorem anf_shannon (A B : Cube n → Bool) :
    anf (n+1) (fun x => A x.1 ^^ (x.2 && B x.1)) = .split (anf n A) (anf n B) := by
  apply eval_injective
  rw [eval_anf]
  funext x
  rcases x with ⟨v,t⟩
  simp only [eval,eval_anf]


def parity : (n : Nat) → (Cube n → Bool) → Bool
  | 0, f => f ()
  | n+1, f => parity n (fun v => f (v,false)) ^^ parity n (fun v => f (v,true))

theorem parity_xor (n : Nat) (f g : Cube n → Bool) :
    parity n (fun x => f x ^^ g x) = (parity n f ^^ parity n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [parity,ih]
    generalize parity n (fun v => f (v,false))=a
    generalize parity n (fun v => f (v,true))=b
    generalize parity n (fun v => g (v,false))=c
    generalize parity n (fun v => g (v,true))=d
    cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem top_anf (n : Nat) (f : Cube n → Bool) : top (anf n f)=parity n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [anf,top,ih,parity_xor,parity]

theorem even_weight_degree_bound (f : Cube n → Bool) (h : parity n f=false) :
    rank (anf n f) ≤ n := by
  apply top_zero_rank_bound
  rw [top_anf]
  exact h

#print axioms eval_anf
#print axioms anf_eval
#print axioms anf_complement
#print axioms anf_shannon
#print axioms top_anf
#print axioms even_weight_degree_bound

end ReverseRoutes.Degree
