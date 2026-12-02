import Reverse.PrincipalBits
import Reverse.FiniteParity
/-! Exact ANF ranks of the actual modular principal partner.
    By Dom the Developer. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace ReverseRoutes.DegreeBridge
open ReverseRoutes.Degree

theorem actual_remainder_parity (a : Int) (n : Nat) (ha : a%2=1) (hn : 1≤n) :
    parity n (remainder a n)=false := by
  exact invariant_parity n (cubePartner a n) (remainder a n)
    (cubePartner_involution a n) (cubePartner_no_fixed a n (by omega) ha)
    (actual_remainder_invariant a n)

theorem actual_remainder_top (a : Int) (n : Nat) (ha : a%2=1) (hn : 1≤n) :
    top (anf n (remainder a n))=false := by
  rw [top_anf]
  exact actual_remainder_parity a n ha hn

theorem actual_even_top_rank (a : Int) (ha : a%2=0) (t : Nat) :
    rank (anf (t+1) (topBit a (t+1)))=t+2 :=
  even_parameter_growth (fun n => anf n (topBit a n))
    (fun n => anf n (remainder a n)) (actual_anf_recurrence a)
    (actual_even_base a ha) t

theorem actual_one_mod_four_top_rank (a : Int) (ha : a%4=1) (t : Nat) :
    rank (anf (t+2) (topBit a (t+2)))=t+2 :=
  delayed_once_growth (fun n => anf n (topBit a n))
    (fun n => anf n (remainder a n)) (actual_anf_recurrence a)
    (fun n hn => actual_remainder_top a n (by omega) hn)
    (actual_one_mod_four_base a ha) t

theorem actual_three_mod_four_top_rank (a : Int) (ha : a%4=3) (t : Nat) :
    rank (anf (t+3) (topBit a (t+3)))=t+2 :=
  delayed_twice_growth (fun n => anf n (topBit a n))
    (fun n => anf n (remainder a n)) (actual_anf_recurrence a)
    (fun n hn => actual_remainder_top a n (by omega) hn)
    (actual_three_mod_four_base a ha) t

/-- Maximum ANF rank of the actual output-coordinate Boolean functions. -/
def vectorRank (n : Nat) : (m : Nat) → (Cube n → Cube m) → Nat
  | 0, _ => 0
  | m+1, f => max (vectorRank n m (fun x => (f x).1))
      (rank (anf n (fun x => (f x).2)))

theorem anf_constant_rank (n : Nat) (b : Bool) :
    rank (anf n (fun _ => b))=if b then 1 else 0 := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    have hz : (fun _ : Cube n => b ^^ b)=(fun _ => false) := by
      funext x; cases b <;> rfl
    simp only [anf,hz,rank,ih,bump]
    cases b <;> decide

theorem anf_ignore_last_rank (n : Nat) (f : Cube n → Bool) :
    rank (anf (n+1) (fun x => f x.1))=rank (anf n f) := by
  have hf : (fun x : Cube (n+1) => f x.1)=
      (fun x => f x.1 ^^ (x.2 && false)) := by funext x; simp
  rw [hf]
  have hh := congrArg rank (anf_shannon f (fun _ => false))
  simpa [rank,anf_constant_rank,bump] using hh

theorem anf_last_xor_rank (n : Nat) (f : Cube n → Bool) :
    rank (anf (n+1) (fun x => x.2 ^^ f x.1))=max 2 (rank (anf n f)) := by
  have hf : (fun x : Cube (n+1) => x.2 ^^ f x.1)=
      (fun x => f x.1 ^^ (x.2 && true)) := by
    funext x; simp only [Bool.and_true]; exact Bool.xor_comm _ _
  rw [hf]
  have hh := congrArg rank (anf_shannon f (fun _ => true))
  simpa [rank,anf_constant_rank,bump,Nat.max_comm] using hh

theorem vectorRank_ignore_last (n m : Nat) (f : Cube n → Cube m) :
    vectorRank (n+1) m (fun x => f x.1)=vectorRank n m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 := ih (fun x => (f x).1)
    have h2 := anf_ignore_last_rank n (fun x => (f x).2)
    exact congr (congrArg max h1) h2

/-- The degree recurrence now applies to the whole, concrete modular map. -/
theorem actual_vectorRank_step (a : Int) (n : Nat) :
    vectorRank (n+1) (n+1) (cubePartner a (n+1))=
      max (vectorRank n n (cubePartner a n)) (max 2 (rank (anf n (topBit a n)))) := by
  have hf : cubePartner a (n+1)=
      fun x => (cubePartner a n x.1,x.2 ^^ topBit a n x.1) := by
    funext x; exact cubePartner_split a n x.1 x.2
  rw [hf]
  change max (vectorRank (n+1) n (fun x => cubePartner a n x.1))
    (rank (anf (n+1) (fun x => x.2 ^^ topBit a n x.1))) = _
  rw [vectorRank_ignore_last,anf_last_xor_rank]

theorem actual_vectorRank_one (a : Int) :
    vectorRank 1 1 (cubePartner a 1)=2 := by
  rw [actual_vectorRank_step]
  have h:=rank_bound (anf 0 (topBit a 0))
  change max 0 (max 2 (rank (anf 0 (topBit a 0))))=2
  omega

theorem actual_even_vectorRank (a : Int) (ha : a%2=0) (m : Nat) (hm : 1≤m) :
    vectorRank m m (cubePartner a m)=max 2 m := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => exact actual_vectorRank_one a
    | succ t =>
      rw [actual_vectorRank_step,ih (by omega),actual_even_top_rank a ha t]
      omega

theorem actual_one_mod_four_vectorRank (a : Int) (ha : a%4=1) (m : Nat) (hm : 1≤m) :
    vectorRank m m (cubePartner a m)=max 2 (m-1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => exact actual_vectorRank_one a
    | succ t =>
      rw [actual_vectorRank_step,ih (by omega)]
      cases t with
      | zero => have h:=rank_bound (anf 1 (topBit a 1)); simp only [Nat.reduceAdd] at *; omega
      | succ t => rw [actual_one_mod_four_top_rank a ha t]; omega

theorem actual_three_mod_four_vectorRank (a : Int) (ha : a%4=3) (m : Nat) (hm : 1≤m) :
    vectorRank m m (cubePartner a m)=max 2 (m-2) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => exact actual_vectorRank_one a
    | succ t =>
      rw [actual_vectorRank_step,ih (by omega)]
      cases t with
      | zero => have h:=rank_bound (anf 1 (topBit a 1)); simp only [Nat.reduceAdd] at *; omega
      | succ t =>
        cases t with
        | zero => have h:=actual_three_mod_four_constant a ha; simp only [Nat.reduceAdd] at *; omega
        | succ t => rw [actual_three_mod_four_top_rank a ha t]; omega

/-- Zero-polynomial degree is taken to be zero. For these bijections rank≥2. -/
def vectorDegree (n m : Nat) (f : Cube n → Cube m) : Nat := vectorRank n m f-1

theorem actual_even_vectorDegree (a : Int) (ha : a%2=0) (m : Nat) (hm : 1≤m) :
    vectorDegree m m (cubePartner a m)=max 1 (m-1) := by
  unfold vectorDegree
  rw [actual_even_vectorRank a ha m hm]
  omega

theorem actual_one_mod_four_vectorDegree (a : Int) (ha : a%4=1) (m : Nat) (hm : 1≤m) :
    vectorDegree m m (cubePartner a m)=max 1 (m-2) := by
  unfold vectorDegree
  rw [actual_one_mod_four_vectorRank a ha m hm]
  omega

theorem actual_three_mod_four_vectorDegree (a : Int) (ha : a%4=3) (m : Nat) (hm : 1≤m) :
    vectorDegree m m (cubePartner a m)=max 1 (m-3) := by
  unfold vectorDegree
  rw [actual_three_mod_four_vectorRank a ha m hm]
  omega

#print axioms actual_even_vectorDegree
#print axioms actual_one_mod_four_vectorDegree
#print axioms actual_three_mod_four_vectorDegree
end ReverseRoutes.DegreeBridge
