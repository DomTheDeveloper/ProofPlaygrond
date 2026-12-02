import Reverse.AffineCoordinates
/-! Actual ANF degree invariance under the sign-coordinate shear.
Author: Dom the Developer. All operations act on genuine coefficient trees. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace ReverseRoutes.DegreeBridge
open ReverseRoutes.Degree

theorem bump_monotone {a b : Nat} (h : a ≤ b) : bump a ≤ bump b := by
  unfold bump
  split <;> split <;> omega

theorem bump_max (a b : Nat) : bump (max a b) = max (bump a) (bump b) := by
  unfold bump
  split <;> split <;> split <;> omega

theorem le_bump (a : Nat) : a ≤ bump a := by
  unfold bump
  split <;> omega

theorem bump_le_of_sub_one {a b : Nat} (h : a ≤ b-1) : bump a ≤ b := by
  unfold bump
  split <;> omega

def polyXor : {n : Nat} → Poly n → Poly n → Poly n
  | 0, .atom b, .atom c => .atom (b ^^ c)
  | _+1, .split p q, .split r s => .split (polyXor p r) (polyXor q s)

theorem eval_polyXor (p r : Poly n) :
    eval (polyXor p r) = fun x => eval p x ^^ eval r x := by
  induction p with
  | atom b => cases r with | atom c => funext x; cases x; rfl
  | @split n p q hp hq =>
    cases r with
    | split r s =>
      funext x
      rcases x with ⟨v,t⟩
      simp only [polyXor,eval,hp,hq]
      cases h0 : eval p v <;> cases h1 : eval q v <;>
        cases h2 : eval r v <;> cases h3 : eval s v <;> cases t <;> decide

theorem rank_polyXor_le (p r : Poly n) : rank (polyXor p r) ≤ max (rank p) (rank r) := by
  induction p with
  | atom b => cases r with | atom c => cases b <;> cases c <;> decide
  | @split n p q hp hq =>
    cases r with
    | split r s =>
      have h0 := hp r
      have h1 := bump_monotone (hq s)
      rw [bump_max] at h1
      simp only [polyXor,rank]
      omega

theorem polyXor_assoc (p q r : Poly n) :
    polyXor p (polyXor q r) = polyXor (polyXor p q) r := by
  apply eval_injective
  funext x
  simp only [eval_polyXor]
  cases h0 : eval p x <;> cases h1 : eval q x <;> cases h2 : eval r x <;> decide

theorem anf_xor (f g : Cube n → Bool) :
    anf n (fun x => f x ^^ g x) = polyXor (anf n f) (anf n g) := by
  apply eval_injective
  rw [eval_anf,eval_polyXor,eval_anf,eval_anf]

theorem rank_anf_xor_le (f g : Cube n → Bool) :
    rank (anf n (fun x => f x ^^ g x)) ≤ max (rank (anf n f)) (rank (anf n g)) := by
  rw [anf_xor]
  exact rank_polyXor_le _ _

/-- Substitution of NOT for every input coordinate in the actual ANF. -/
def polyTranslate : Poly n → Poly n
  | .atom b => .atom b
  | .split p q => .split (polyXor (polyTranslate p) (polyTranslate q)) (polyTranslate q)

theorem eval_polyTranslate (p : Poly n) :
    eval (polyTranslate p) = fun x => eval p (cubeNot n x) := by
  induction p with
  | atom b => funext x; cases x; rfl
  | @split n p q hp hq =>
    funext x
    rcases x with ⟨v,t⟩
    simp only [polyTranslate,eval,eval_polyXor,hp,hq,cubeNot]
    cases h0 : eval p (cubeNot n v) <;> cases h1 : eval q (cubeNot n v) <;> cases t <;> decide

theorem polyTranslate_involutive (p : Poly n) : polyTranslate (polyTranslate p)=p := by
  apply eval_injective
  funext x
  simp only [eval_polyTranslate,cubeNot_involutive]

theorem rank_polyTranslate_le (p : Poly n) : rank (polyTranslate p) ≤ rank p := by
  induction p with
  | atom b => exact Nat.le_refl _
  | split p q hp hq =>
    have h0 := rank_polyXor_le (polyTranslate p) (polyTranslate q)
    have h1 := bump_monotone hq
    have h2 := le_bump (rank q)
    simp only [polyTranslate,rank]
    omega

theorem rank_polyTranslate (p : Poly n) : rank (polyTranslate p)=rank p := by
  have h1 := rank_polyTranslate_le p
  have h2 := rank_polyTranslate_le (polyTranslate p)
  rw [polyTranslate_involutive] at h2
  omega

def difference (p : Poly n) : Poly n := polyXor p (polyTranslate p)

theorem eval_difference (p : Poly n) :
    eval (difference p) = fun x => eval p x ^^ eval p (cubeNot n x) := by
  simp only [difference,eval_polyXor,eval_polyTranslate]

theorem difference_split (p q : Poly n) :
    difference (.split p q) =
      .split (polyXor (difference p) (polyTranslate q)) (difference q) := by
  simp only [difference,polyTranslate,polyXor]
  rw [polyXor_assoc]

/-- Translation finite differences lower actual ANF degree by at least one. -/
theorem rank_difference_le (p : Poly n) : rank (difference p) ≤ rank p-1 := by
  induction p with
  | atom b => cases b <;> decide
  | split p q hp hq =>
    rw [difference_split]
    have h0 := rank_polyXor_le (difference p) (polyTranslate q)
    rw [rank_polyTranslate] at h0
    have h1 := bump_le_of_sub_one hq
    simp only [rank]
    by_cases hz : rank q = 0
    · have hb : bump (rank q) = 0 := by simp [bump,hz]
      rw [hb]
      omega
    · have hb : bump (rank q) = rank q+1 := by simp [bump,hz]
      rw [hb]
      omega

theorem anf_cubeNot (f : Cube n → Bool) :
    anf n (fun x => f (cubeNot n x)) = polyTranslate (anf n f) := by
  apply eval_injective
  rw [eval_anf,eval_polyTranslate,eval_anf]

theorem rank_anf_cubeNot (f : Cube n → Bool) :
    rank (anf n (fun x => f (cubeNot n x))) = rank (anf n f) := by
  rw [anf_cubeNot,rank_polyTranslate]

theorem rank_anf_difference_le (f : Cube n → Bool) :
    rank (anf n (fun x => f x ^^ f (cubeNot n x))) ≤ rank (anf n f)-1 := by
  rw [anf_xor,anf_cubeNot]
  exact rank_difference_le (anf n f)

/-- Exact coefficient transformation for the controlled coordinate NOT. -/
def polyShear (p : Poly (n+1)) : Poly (n+1) :=
  match p with
  | .split a b => .split a (polyXor (difference a) (polyTranslate b))

theorem eval_polyShear (p : Poly (n+1)) :
    eval (polyShear p) = fun x => eval p (shear n x) := by
  cases p with
  | split a b =>
    funext x
    rcases x with ⟨v,t⟩
    cases t <;> simp [polyShear,eval,shear,eval_polyXor,eval_difference,eval_polyTranslate]
    all_goals
      cases h0 : eval a v <;> cases h1 : eval a (cubeNot n v) <;>
        cases h2 : eval b (cubeNot n v) <;> decide

theorem polyShear_involutive (p : Poly (n+1)) : polyShear (polyShear p)=p := by
  apply eval_injective
  funext x
  simp only [eval_polyShear,shear_involutive]

theorem rank_polyShear_le (p : Poly (n+1)) : rank (polyShear p) ≤ rank p := by
  cases p with
  | split a b =>
    have h0 := rank_polyXor_le (difference a) (polyTranslate b)
    rw [rank_polyTranslate] at h0
    have h1 := bump_monotone h0
    rw [bump_max] at h1
    have h2 := bump_le_of_sub_one (rank_difference_le a)
    simp only [polyShear,rank]
    omega

theorem rank_polyShear (p : Poly (n+1)) : rank (polyShear p)=rank p := by
  have h1 := rank_polyShear_le p
  have h2 := rank_polyShear_le (polyShear p)
  rw [polyShear_involutive] at h2
  omega

theorem anf_shear (n : Nat) (f : Cube (n+1) → Bool) :
    anf (n+1) (fun x => f (shear n x)) = polyShear (anf (n+1) f) := by
  apply eval_injective
  rw [eval_anf,eval_polyShear,eval_anf]

/-- Exact actual ANF-rank preservation, with no assumed degree bound. -/
theorem rank_anf_shear (n : Nat) (f : Cube (n+1) → Bool) :
    rank (anf (n+1) (fun x => f (shear n x))) = rank (anf (n+1) f) := by
  rw [anf_shear,rank_polyShear]

end ReverseRoutes.DegreeBridge
