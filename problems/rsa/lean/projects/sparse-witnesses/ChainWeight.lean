import OrderSearch

/-! Binary weight and a two-step bound for unrestricted multiplication chains. -/
namespace SparseWitness
open OrderSearch

def weight (n : Nat) : Nat :=
  if n = 0 then 0 else weight (n/2) + n%2
termination_by n
decreasing_by omega

@[simp] theorem weight_zero : weight 0 = 0 := by rw [weight]; decide

theorem weight_decompose (n : Nat) : weight n = weight (n/2) + n%2 := by
  by_cases h : n=0
  · simp [h]
  · rw [weight, if_neg h]

theorem weight_bits {u v : Nat} (hv : v<2) : weight (2*u+v) = weight u+v := by
  rw [weight_decompose (2*u+v)]
  have a : (2*u+v)/2=u := by omega
  have b : (2*u+v)%2=v := by omega
  rw [a,b]

@[simp] theorem weight_one : weight 1=1 := by
  simpa using weight_bits (u:=0) (v:=1) (by decide)

theorem weight_double (x : Nat) : weight (x+x)=weight x := by
  simpa [Nat.two_mul] using weight_bits (u:=x) (v:=0) (by decide)

private theorem weight_carry (n x y c : Nat) (total : x+y=n) (hc : c≤1) :
    weight (x+y+c) ≤ weight x+weight y+c := by
  induction n using Nat.strongRecOn generalizing x y c with
  | ind n ih =>
    by_cases zero : n=0
    · have hx : x=0 := by omega
      have hy : y=0 := by omega
      rcases (show c=0 ∨ c=1 by omega) with h|h <;> simp [hx,hy,h]
    · let t := x%2+y%2+c
      have ht : t≤3 := by dsimp [t]; omega
      have smaller : x/2+y/2<n := by omega
      have bound := ih _ smaller (x/2) (y/2) (t/2) rfl (by omega)
      have split : x+y+c=2*(x/2+y/2+t/2)+t%2 := by dsimp [t]; omega
      rw [split, weight_bits (by omega), weight_decompose x, weight_decompose y]
      dsimp [t] at *
      omega

theorem weight_add (x y : Nat) : weight (x+y) ≤ weight x+weight y := by
  simpa using weight_carry (x+y) x y 0 rfl (by decide)

theorem weight_append (h u v : Nat) (hv : v<2^h) :
    weight (2^h*u+v)=weight u+weight v := by
  induction h generalizing u v with
  | zero =>
    have : v=0 := by simpa using hv
    simp [this]
  | succ h ih =>
    rw [Nat.pow_succ] at hv ⊢
    have rearr : 2^h*2*u+v=2*(2^h*u+v/2)+v%2 := by
      have m : 2^h*2*u=2*(2^h*u) := by ac_rfl
      rw [m]; omega
    rw [rearr, weight_bits (by omega), ih u (v/2) (by omega), weight_decompose v]
    omega

theorem weight_complement (h x y : Nat) (total : x+y+1=2^h) :
    weight x+weight y=h := by
  induction h generalizing x y with
  | zero =>
    simp at total
    have hx : x=0 := by omega
    have hy : y=0 := by omega
    simp [hx,hy]
  | succ h ih =>
    rw [Nat.pow_succ] at total
    have halves : x/2+y/2+1=2^h := by omega
    have prev := ih _ _ halves
    rw [weight_decompose x, weight_decompose y]
    omega

def Bounded (xs : List Nat) (v w : Nat) : Prop :=
  ∀ x∈xs, x≤v ∧ weight x≤w

private theorem one_double {xs v w x} (b : Bounded xs v w) (hx : x∈xs) :
    Bounded ((x+x)::xs) (2*v) w := by
  intro e he
  rcases List.mem_cons.mp he with eq|old
  · subst e
    have := b x hx
    rw [weight_double]; omega
  · have := b e old; omega

private theorem two_steps {xs v w u z x y} (b : Bounded xs v w) (hu : u∈xs) (hz : z∈xs)
    (hx : x∈(u+z)::xs) (hy : y∈(u+z)::xs) (diff : x≠y) :
    Bounded ((x+y)::(u+z)::xs) (3*v) (3*w) := by
  have bu := b u hu
  have bz := b z hz
  have sum := weight_add u z
  intro e he
  rcases List.mem_cons.mp he with eq|old
  · subst e
    have xy := weight_add x y
    rcases List.mem_cons.mp hx with ex|ox <;> rcases List.mem_cons.mp hy with ey|oy
    · omega
    · subst x; have := b y oy; omega
    · subst y; have := b x ox; omega
    · have := b x ox; have := b y oy; omega
  · rcases List.mem_cons.mp old with eq|old
    · subst e; omega
    · have := b e old; omega

/-- An equal-operand final step is one doubling. An unequal-operand final step
can be grouped with its predecessor: one input existed two steps earlier. -/
theorem chain_packing {n xs} (chain : Chain n xs) :
    ∃ a b : Nat, n=a+2*b ∧ Bounded xs (2^a*3^b) (3^b) := by
  induction n using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    cases chain with
    | start =>
      refine ⟨0,0,rfl,?_⟩
      intro e he
      simp at he
      simp [he]
    | @step j ys x y prev hx hy =>
      by_cases eq : x=y
      · subst y
        obtain ⟨a,b,cost,bd⟩ := ih j (by omega) prev
        refine ⟨a+1,b,by omega,?_⟩
        have h := one_double bd hx
        rw [Nat.pow_succ]
        have m : 2^a*2*3^b=2*(2^a*3^b) := by ac_rfl
        simpa only [m] using h
      · cases prev with
        | start => simp at hx hy; omega
        | @step i base u z past hu hz =>
          obtain ⟨a,b,cost,bd⟩ := ih i (by omega) past
          refine ⟨a,b+1,by omega,?_⟩
          have h := two_steps bd hu hz hx hy eq
          rw [Nat.pow_succ]
          have m : 2^a*(3^b*3)=3*(2^a*3^b) := by ac_rfl
          rw [m, Nat.mul_comm (3^b) 3]; exact h

theorem residue_chain (k : Nat) :
    ∃ xs, Chain k xs ∧ 1∈xs ∧ 2^k∈xs := by
  induction k with
  | zero => exact ⟨[1],Chain.start,by decide,by decide⟩
  | succ k ih =>
    obtain ⟨xs,ch,one,last⟩ := ih
    refine ⟨(2^k+2^k)::xs,Chain.step ch last last,List.mem_cons_of_mem _ one,?_⟩
    rw [Nat.pow_succ, Nat.mul_two]; exact List.mem_cons_self

theorem plus_chain (k : Nat) : ∃ xs, Chain (k+1) xs ∧ 2^k+1∈xs := by
  obtain ⟨xs,ch,one,last⟩ := residue_chain k
  exact ⟨_,Chain.step ch last one,List.mem_cons_self⟩

private theorem grows {C J b : Nat} (atJ : C*3^J≤4^J) (le : J≤b) : C*3^b≤4^b := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.pow_add,Nat.pow_add,← Nat.mul_assoc]
  exact Nat.mul_le_mul atJ (Nat.pow_le_pow_left (by decide : 3≤4) _)

/-- Explicit integer lower bound, independent of any external addition-chain theorem. -/
theorem short_chain_weight {t e r d k J : Nat} {xs : List Nat} (chain : Chain t xs) (mem : e∈xs)
    (short : t≤k+1) (low : r≤e) (form : d*r=2^k+1) (atJ : 2*d*3^J≤4^J) :
    weight e < 3^J := by
  obtain ⟨a,b,cost,bd⟩ := chain_packing chain
  obtain ⟨size,w⟩ := bd e mem
  have flip : (2^a*3^b)*4^b=2^(a+2*b)*3^b := by
    rw [Nat.pow_add, Nat.pow_mul]; change (2^a*3^b)*4^b=(2^a*4^b)*3^b; ac_rfl
  have h : r*4^b < r*(2*d*3^b) := calc
    r*4^b ≤ (2^a*3^b)*4^b := Nat.mul_le_mul_right _ (Nat.le_trans low size)
    _ = _ := flip
    _ ≤ 2^(k+1)*3^b := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ < (2*(d*r))*3^b := by
      apply Nat.mul_lt_mul_of_pos_right _ (Nat.pow_pos (by decide))
      rw [form,Nat.pow_succ]; omega
    _ = r*(2*d*3^b) := by ac_rfl
  have bad := Nat.lt_of_mul_lt_mul_left h
  have small : b<J := by
    by_cases hn : J≤b
    · have g := grows atJ hn; omega
    · omega
  exact Nat.lt_of_le_of_lt w (Nat.pow_lt_pow_of_lt (by decide) small)

end SparseWitness
#print axioms SparseWitness.chain_packing
#print axioms SparseWitness.short_chain_weight
