import Reverse.AffineDegree
/-! Vectorial degree transfer for the explicit Boolean coordinate shear.
    By Dom the Developer. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace ReverseRoutes.DegreeBridge
open ReverseRoutes.Degree

/-- XOR of every output coordinate with one Boolean control. -/
theorem vectorRank_controlled_not_le (n m : Nat) (f : Cube n → Cube m) (b : Cube n → Bool) :
    vectorRank n m (fun x => if b x then cubeNot m (f x) else f x)≤
      max (vectorRank n m f) (rank (anf n b)) := by
  induction m with
  | zero => simp only [vectorRank]; omega
  | succ m ih =>
    have h0:=ih (fun x => (f x).1)
    have h1:=rank_anf_xor_le (fun x => (f x).2) b
    have hf : (fun x => if b x then cubeNot (m+1) (f x) else f x)=
      fun x => ((if b x then cubeNot m (f x).1 else (f x).1),(f x).2 ^^ b x) := by
      funext x
      rcases hfx : f x with ⟨v,t⟩
      cases b x <;> cases t <;> rfl
    rw [hf]
    change max (vectorRank n m (fun x => if b x then cubeNot m (f x).1 else (f x).1))
      (rank (anf n (fun x => (f x).2 ^^ b x)))≤
      max (max (vectorRank n m (fun x => (f x).1)) (rank (anf n (fun x => (f x).2))))
        (rank (anf n b))
    omega

theorem vectorRank_post_shear_le (n m : Nat) (f : Cube n → Cube (m+1)) :
    vectorRank n (m+1) (fun x => shear m (f x))≤vectorRank n (m+1) f := by
  have h:=vectorRank_controlled_not_le n m (fun x => (f x).1) (fun x => (f x).2)
  change max (vectorRank n m (fun x => if (f x).2 then cubeNot m (f x).1 else (f x).1))
    (rank (anf n (fun x => (f x).2)))≤
      max (vectorRank n m (fun x => (f x).1)) (rank (anf n (fun x => (f x).2)))
  omega

theorem vectorRank_post_shear (n m : Nat) (f : Cube n → Cube (m+1)) :
    vectorRank n (m+1) (fun x => shear m (f x))=vectorRank n (m+1) f := by
  have h1:=vectorRank_post_shear_le n m f
  have h2:=vectorRank_post_shear_le n m (fun x => shear m (f x))
  simp only [shear_involutive] at h2
  change vectorRank n (m+1) f≤vectorRank n (m+1) (fun x => shear m (f x)) at h2
  omega

theorem vectorDegree_post_shear (n m : Nat) (f : Cube n → Cube (m+1)) :
    vectorDegree n (m+1) (fun x => shear m (f x))=vectorDegree n (m+1) f := by
  unfold vectorDegree
  rw [vectorRank_post_shear]

theorem sign_coordinate_rank (n : Nat) (c : Bool) :
    rank (anf (n+1) (fun x => c ^^ x.2))=2 := by
  have hf : (fun x : Cube (n+1) => c ^^ x.2)=(fun x => x.2 ^^ c) := by
    funext x; exact Bool.xor_comm _ _
  rw [hf]
  have h:=anf_last_xor_rank n (fun _ => c)
  rw [anf_constant_rank] at h
  cases c <;> simpa using h

theorem vectorRank_append_sign (n m : Nat) (f : Cube n → Cube m) (c : Bool) :
    vectorRank (n+1) (m+1) (fun x => (f x.1,c ^^ x.2))=
      max (vectorRank n m f) 2 := by
  change max (vectorRank (n+1) m (fun x => f x.1))
    (rank (anf (n+1) (fun x => c ^^ x.2)))=_
  rw [vectorRank_ignore_last,sign_coordinate_rank]

theorem vectorDegree_append_sign (n m : Nat) (f : Cube n → Cube m) (c : Bool) :
    vectorDegree (n+1) (m+1) (fun x => (f x.1,c ^^ x.2))=
      max 1 (vectorDegree n m f) := by
  unfold vectorDegree
  rw [vectorRank_append_sign]
  omega


theorem vectorRank_pre_shear (n m : Nat) (f : Cube (n+1) → Cube m) :
    vectorRank (n+1) m (fun x => f (shear n x))=vectorRank (n+1) m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h0:=ih (fun x => (f x).1)
    have h1:=rank_anf_shear n (fun x => (f x).2)
    change max (vectorRank (n+1) m (fun x => (f (shear n x)).1))
      (rank (anf (n+1) (fun x => (f (shear n x)).2)))=
      max (vectorRank (n+1) m (fun x => (f x).1))
        (rank (anf (n+1) (fun x => (f x).2)))
    exact congr (congrArg max h0) h1

theorem vectorDegree_pre_shear (n m : Nat) (f : Cube (n+1) → Cube m) :
    vectorDegree (n+1) m (fun x => f (shear n x))=vectorDegree (n+1) m f := by
  unfold vectorDegree
  rw [vectorRank_pre_shear]

theorem vectorDegree_conjugated_append (n m : Nat) (f : Cube n → Cube m) (c : Bool) :
    vectorDegree (n+1) (m+1)
      (fun x => shear m (f (shear n x).1,c ^^ (shear n x).2))=
      max 1 (vectorDegree n m f) := by
  have hp:=vectorDegree_post_shear (n+1) m
    (fun x => (f (shear n x).1,c ^^ (shear n x).2))
  have hi:=vectorDegree_pre_shear n (m+1) (fun x => (f x.1,c ^^ x.2))
  exact hp.trans (hi.trans (vectorDegree_append_sign n m f c))

#print axioms vectorDegree_conjugated_append
end ReverseRoutes.DegreeBridge
