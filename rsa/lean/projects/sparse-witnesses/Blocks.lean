import ChainWeight

/-! The binary blocks in (2^k+1)/(2^h+1), k=h(2m+1). -/
namespace SparseWitness

def tail (A : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => (A*A)*tail A m + (A-1)

def firstOrder (A m : Nat) := A*tail A m+1

theorem block_product (A m : Nat) (pos : 0<A) :
    (A+1)*firstOrder A m=A^(2*m+1)+1 := by
  induction m with
  | zero => simp [firstOrder,tail]
  | succ m ih =>
    have pred : A-1+1=A := by omega
    have mulPred : A*(A-1)+A=A*A := by
      simpa only [Nat.mul_add,Nat.mul_one] using congrArg (fun t => A*t) pred
    have square : (A+1)*(A-1)+1=A*A := by rw [Nat.add_mul,Nat.one_mul]; omega
    have step : firstOrder A (m+1)+(A-1)=A*A*firstOrder A m := by
      simp only [firstOrder,tail,Nat.mul_add,Nat.mul_one]
      have rearr : A*(A*A*tail A m)=A*A*(A*tail A m) := by ac_rfl
      omega
    have id : (A+1)*firstOrder A (m+1)+A*A=A*A*((A+1)*firstOrder A m)+1 := calc
      _ = (A+1)*firstOrder A (m+1)+((A+1)*(A-1)+1) := by rw [square]
      _ = (A+1)*(firstOrder A (m+1)+(A-1))+1 := by rw [Nat.mul_add,Nat.add_assoc]
      _ = _ := by rw [step]; ac_rfl
    rw [ih,Nat.mul_add,Nat.mul_one] at id
    have ex : 2*(m+1)+1=(2*m+1)+2 := by omega
    rw [ex,Nat.pow_add]
    have sq : A*A*A^(2*m+1)=A^(2*m+1)*A^2 := by rw [show A^2=A*A by simp [Nat.pow_succ]]; ac_rfl
    omega

theorem quotient_form (h m : Nat) :
    (2^h+1)*firstOrder (2^h) m=2^(h*(2*m+1))+1 := by
  rw [Nat.pow_mul]
  exact block_product _ _ (Nat.two_pow_pos h)

private theorem low_digits {A j : Nat} (hp : 0<j) (ub : j≤A) :
    j*(A-1)=A*(j-1)+(A-j) := by
  have one : A-1+1=A := by omega
  have jone : j-1+1=j := by omega
  have p := congrArg (fun t => j*t) one
  have q := congrArg (fun t => A*t) jone
  simp only [Nat.mul_add,Nat.mul_one] at p q
  rw [Nat.mul_comm j A] at p
  omega

theorem weight_tail (h m j : Nat) (pj : 0<j) (uj : j≤2^h) :
    weight (j*tail (2^h) m)=m*h := by
  let A := 2^h
  have low : j*(A-1) < 2^(h+h) := by
    rw [Nat.pow_add]
    have pos := Nat.two_pow_pos h
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ uj)
      (Nat.mul_lt_mul_of_pos_left (show A-1<A by dsimp [A]; omega) pos)
  have wl : weight (j*(A-1))=h := by
    rw [low_digits pj uj,weight_append h (j-1) (A-j) (by dsimp [A]; omega)]
    exact weight_complement _ _ _ (by dsimp [A]; omega)
  induction m with
  | zero => simp [tail]
  | succ m ih =>
    change weight (j*((A*A)*tail A m+(A-1)))=(m+1)*h
    have factor : j*((A*A)*tail A m)=2^(h+h)*(j*tail A m) := by
      rw [Nat.pow_add]; dsimp [A]; ac_rfl
    rw [Nat.mul_add, factor, weight_append _ _ _ low, ih,wl,Nat.succ_mul]

theorem weight_small (h m j : Nat) (ph : 0<h) (pj : 0<j) (uj : j≤2^h) :
    weight (j*firstOrder (2^h) m)=m*h+weight j := by
  have Apos : 1<2^h := by exact Nat.one_lt_two_pow (by omega)
  have proper (u : Nat) (pu : 0<u) (hu : u<2^h) :
      weight (u*firstOrder (2^h) m)=m*h+weight u := by
    have split : u*firstOrder (2^h) m=2^h*(u*tail (2^h) m)+u := by
      simp only [firstOrder,Nat.mul_add,Nat.mul_one]; ac_rfl
    rw [split,weight_append h _ _ hu,weight_tail h m u pu (by omega)]
  by_cases small : j<2^h
  · exact proper _ pj small
  · have eq : j=2^h := by omega
    subst j
    have wshift (x : Nat) : weight (2^h*x)=weight x := by
      simpa using weight_append h x 0 (Nat.two_pow_pos _)
    have wr := proper 1 (by decide) Apos
    have wp : weight (2^h)=1 := by simpa using wshift 1
    simpa [wshift,wp] using wr

private theorem positive_weight {j : Nat} (p : 0<j) : 0<weight j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    rw [weight_decompose j]
    by_cases b : j/2=0
    · omega
    · have := ih (j/2) (by omega) (by omega); omega

/-- Every preliminary multiple and every additional rival reachable at depth k+1
has high binary weight. The coefficient 2^h+1 is the sole exception. -/
theorem weight_rival (h m j : Nat) (ph : 0<h) (big : 2<firstOrder (2^h) m)
    (pj : 0<j) (uj : j<2*(2^h+1)) (avoid : j≠2^h+1) :
    m*h+1 ≤ weight (j*firstOrder (2^h) m) := by
  let A := 2^h
  let R := firstOrder A m
  let k := h*(2*m+1)
  have Apos : 1<A := Nat.one_lt_two_pow (by omega)
  have form : (A+1)*R=2^k+1 := quotient_form _ _
  have smallWeight (u : Nat) (p : 0<u) (z : u≤A) : m*h+1≤weight (u*R) := by
    rw [show weight (u*R)=m*h+weight u from weight_small h m u ph p z]
    have := positive_weight p; omega
  change m*h+1≤weight (j*R)
  change j<2*(A+1) at uj
  change j≠A+1 at avoid
  by_cases small : j≤A
  · exact smallWeight _ pj small
  · let u := j-(A+1)
    have pu : 0<u := by dsimp [u]; omega
    have hu : u≤A := by dsimp [u]; omega
    have jr : j=A+1+u := by dsimp [u]; omega
    have ar : A*R+R=2^k+1 := by simpa [Nat.add_mul] using form
    have ur := Nat.mul_le_mul_right R hu
    have part : u*R+1<2^k := by change 2<R at big; omega
    have expand : j*R=2^k+(u*R+1) := by rw [jr,Nat.add_mul,form]; omega
    by_cases edge : u+1=A
    · have twice : j=2*A := by omega
      rw [twice,Nat.mul_assoc,Nat.two_mul,weight_double]
      exact smallWeight A (by omega) (by omega)
    · have leading : weight (j*R)=1+weight (u*R+1) := by
        rw [expand,show 2^k+(u*R+1)=2^k*1+(u*R+1) by simp, weight_append _ _ _ part,weight_one]
      rw [leading]
      by_cases full : u=A
      · rw [full]
        have rest : weight (A*R+1)=weight R+1 := by simpa only [weight_one] using weight_append h R 1 Apos
        have base := smallWeight 1 (by decide) (by omega)
        simp only [Nat.one_mul] at base
        omega
      · have p : u+1<A := by omega
        have e : u*R+1=2^h*(u*tail A m)+(u+1) := by
          dsimp [R,firstOrder]; rw [Nat.mul_add,Nat.mul_one,Nat.add_assoc]
          dsimp [A]; ac_rfl
        rw [e,weight_append _ _ _ p,weight_tail h m u pu hu]
        omega

end SparseWitness
#print axioms SparseWitness.quotient_form
#print axioms SparseWitness.weight_rival
