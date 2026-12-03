/-! Bézout saturation of a primitive integer valuation vector.
Proof and formalization by Dom the Developer. -/
namespace CommonExponentCoordinates

def pairing (w v : ι → Int) : List ι → Int
  | [] => 0
  | i :: s => w i * v i + pairing w v s

private theorem scale (s : List ι) (w v : ι → Int) (k : Int) :
    pairing w (fun i => k * v i) s = k * pairing w v s := by
  induction s with
  | nil => simp [pairing]
  | cons i s ih =>
    simp only [pairing, ih, Int.mul_add, Int.mul_left_comm (w i) k]

/-- If (n/d) times a primitive vector has integral coordinates, n is d
times the explicit Bézout combination of those coordinates. -/
theorem primitive_line (s : List ι) (w v z : ι → Int) (n d : Int)
    (prim : pairing w v s = 1) (coord : ∀ i, d * z i = n * v i) :
    n = d * pairing w z s := by
  calc
    n = n * pairing w v s := by rw [prim, Int.mul_one]
    _ = pairing w (fun i => n * v i) s := (scale s w v n).symm
    _ = pairing w (fun i => d * z i) s := by rw [funext coord]
    _ = d * pairing w z s := scale s w z d

/-- The pivot gives a/d directly. Subtraction of its integer contribution
reduces the second column to the primitive-vector lemma. -/
theorem integral_coordinates (s : List ι) (j : ι) (w u v z : ι → Int) (a b d : Int)
    (hu : u j = 1) (hv : v j = 0) (prim : pairing w v s = 1)
    (coord : ∀ i, d * z i = a * u i + b * v i) :
    ∃ m n : Int, a = d * m ∧ b = d * n := by
  have pivot : d * z j = a := by simpa [hu, hv] using coord j
  let r (i : ι) := z i - z j * u i
  have hr (i : ι) : d * r i = b * v i := by
    change d * (z i - z j * u i) = _
    rw [Int.mul_sub, ← Int.mul_assoc d, pivot, coord i]
    omega
  exact ⟨z j, pairing w r s, pivot.symm, primitive_line s w v r b d prim hr⟩

#print axioms integral_coordinates
#print axioms primitive_line
end CommonExponentCoordinates
