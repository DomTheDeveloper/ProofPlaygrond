import RectangleSieve

/-! Sparse binary multiples from public digit positions. Lists enumerate padded ordered
slots, so repeated values or repeated digit positions affect size but never correctness. -/
namespace Antiprime.SparseCover

/-- A zero slot or one of the k nonzero binary place values. -/
def digits (k : ℕ) : List ℕ := 0 :: (List.range k).map (fun i => 2^i)

/-- The list of sums of s public slots. A zero slot pads a shorter representation. -/
def offsets (k : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | s+1 =>
    let prev := offsets k s
    (digits k).flatMap (fun a => prev.map (fun b => a+b))

theorem length_offsets (k s : ℕ) : (offsets k s).length = (k+1)^s := by
  induction s with
  | zero => simp [offsets]
  | succ s ih =>
    rw [offsets, List.length_flatMap]
    simp only [List.length_map]
    rw [List.map_const', List.sum_replicate_nat, ih, pow_succ]
    simp [digits, Nat.mul_comm]

theorem mem_zero (k s : ℕ) : 0 ∈ offsets k s := by
  induction s with
  | zero => simp [offsets]
  | succ s ih =>
    exact List.mem_flatMap.mpr ⟨0,by simp [digits],List.mem_map.mpr ⟨0,ih,rfl⟩⟩

/-- The finite, public slot generator covers every list of at most s allowed exponents. -/
theorem represent {k s : ℕ} {es : List ℕ} (h : es.length ≤ s) (hpos : ∀ i ∈ es, i<k) :
    (es.map (fun i => 2^i)).sum ∈ offsets k s := by
  induction s generalizing es with
  | zero =>
    have hnil : es = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hnil,offsets]
  | succ s ih =>
    cases es with
    | nil => exact mem_zero k (s+1)
    | cons i es =>
      have hi := hpos i (by simp)
      have ht : es.length ≤ s := by simpa using h
      refine List.mem_flatMap.mpr ⟨2^i, ?_, ?_⟩
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
      · exact List.mem_map.mpr ⟨_,ih ht (fun j hj => hpos j (List.mem_cons_of_mem _ hj)),rfl⟩

theorem digit_le {k d : ℕ} (hd : d ∈ digits k) : d ≤ 2^k := by
  rcases List.mem_cons.mp hd with h|h
  · subst d
    exact Nat.zero_le _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt (List.mem_range.mp hj))

theorem offset_le {k s x : ℕ} (hx : x ∈ offsets k s) : x ≤ s*2^k := by
  induction s generalizing x with
  | zero => simpa [offsets] using hx
  | succ s ih =>
    change x ∈ (digits k).flatMap (fun d => (offsets k s).map (fun t => d+t)) at hx
    obtain ⟨d,hd,rest⟩ := List.mem_flatMap.mp hx
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp rest
    have h₁ := digit_le hd
    have h₂ := ih ht
    change d+t=x at eq
    rw [Nat.succ_mul]
    omega

def rows (c k u : ℕ) : List ℕ := (offsets k u).map (c+·)

def find (n c k u v : ℕ) : Option ℕ :=
  let A := rows c k u
  RectangleSieve.findWith n A (offsets k v) (RectangleSieve.columnResidue n A)

theorem cover {k u v : ℕ} (es : List ℕ) (hpos : ∀ i ∈ es, i < k)
    (hs : es.length ≤ u+v) :
    ∃ a ∈ offsets k u, ∃ b ∈ offsets k v, (es.map (fun i => 2^i)).sum = a+b := by
  let l := es.take u
  let r := es.drop u
  have hleft : l.length ≤ u := by simp [l]
  have hright : r.length ≤ v := by simp [r]; omega
  have hl := represent hleft (fun j hj => hpos j (List.mem_of_mem_take hj))
  have hr := represent hright (fun j hj => hpos j (List.mem_of_mem_drop hj))
  refine ⟨_,hl,_,hr,?_⟩
  have heq : l ++ r = es := List.take_append_drop _ _
  conv_lhs => rw [← heq]
  simp

/-- Only n and the public template parameters are passed to the executable. Any hidden
nontrivial divisor of n shared by an anchored sparse integer suffices. -/
theorem recover_sparse_multiple {n c k u v d : ℕ} (hn : 1<n) (hc : 0<c)
    (hspan : c+(u+v)*2^k<n) (es : List ℕ) (hpos : ∀ i ∈ es, i<k)
    (hs : es.length ≤ u+v) (hd : 1<d) (hdn : d ∣ n)
    (hdx : d ∣ c+(es.map (fun i => 2^i)).sum) :
    ∃ f, find n c k u v = some f ∧ f ∣ n ∧ 1<f ∧ f<n := by
  apply RectangleSieve.findWith_complete hn _ _ _ (fun b _ => RectangleSieve.columnResidue_spec ..)
  · intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    have Ax := offset_le hx
    have Bx := offset_le hb
    rw [Nat.add_mul] at hspan
    omega
  obtain ⟨a,ha,b,hb,hrep⟩ := cover es hpos hs
  refine ⟨c+a,List.mem_map.mpr ⟨a,ha,rfl⟩,b,hb,?_⟩
  rw [hrep, ← Nat.add_assoc] at hdx
  have H := Nat.dvd_gcd hdn hdx
  exact hd.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) H)

/-- A conservative position count computed from the product and the fixed term budget.
The public inequality h+2 ≤ n makes every candidate smaller than n. -/
def publicWidth (n h : ℕ) : ℕ := ((n-2)/h).log2

theorem public_span {n h : ℕ} (hh : 0<h) (hn : h+2≤n) :
    1+h*2^(publicWidth n h) < n := by
  have pos := Nat.div_pos (a := n-2) (b := h) (by omega) hh
  have hp := Nat.log2_self_le (Nat.ne_of_gt pos)
  have hmul := Nat.mul_le_mul_left h hp
  have hmax := Nat.mul_div_le (n-2) h
  unfold publicWidth
  omega

/-- For a fixed total budget h, n is the only input varying across instances. -/
def findPublic (n h : ℕ) : Option ℕ :=
  find n 1 (publicWidth n h) (h/2) (h-h/2)

theorem public_recovery {n h d : ℕ} (hh : 0<h) (hn : h+2≤n)
    (es : List ℕ) (hpos : ∀ i ∈ es, i<publicWidth n h) (hlen : es.length≤h)
    (hd : 1<d) (hdn : d ∣ n) (hdx : d ∣ 1+(es.map (fun i => 2^i)).sum) :
    ∃ f, findPublic n h = some f ∧ f ∣ n ∧ 1<f ∧ f<n := by
  have split : h/2+(h-h/2)=h := by omega
  apply recover_sparse_multiple (by omega) (by decide) _ es hpos _ hd hdn hdx
  · simpa only [split] using public_span hh hn
  · simpa only [split] using hlen

/-- Neither prime factor minus one has only two nonzero bits. A multiple
69=1+2²+2⁶ is covered and the first nonunit column exposes 23. -/
theorem public_multiple_example :
    publicWidth 667 2 = 8 ∧ findPublic 667 2 = some 23 ∧
    1+2^2+2^6 = 3*23 ∧ 23*29 = 667 := by decide

end Antiprime.SparseCover
