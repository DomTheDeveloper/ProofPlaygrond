import Init

/-!
# Separation by a finite sieve and decoding with one gcd
Dom the Developer

Leaves may be any natural representatives, including zero and multiples of N.
Replace globally zero leaves by 1 before forming products. Internal nodes cache
products modulo N. The witness selector uses only zero comparisons on the cache.
-/
namespace GeneralSieve

def Prime (p : Nat) : Prop := 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def Separates (p q u : Nat) : Prop :=
  (p ∣ u ∧ ¬ q ∣ u) ∨ (q ∣ u ∧ ¬ p ∣ u)

private theorem coprimeOfMiss {p u : Nat} (hp : Prime p) (h : ¬ p ∣ u) :
    Nat.Coprime p u := by
  rcases hp.2 _ (Nat.gcd_dvd_left p u) with h1 | he
  · exact h1
  · exact False.elim (h (he ▸ Nat.gcd_dvd_right p u))

private theorem distinctCoprime {p q : Nat} (hp : Prime p) (hq : Prime q) (hne : p ≠ q) :
    Nat.Coprime p q := by
  apply coprimeOfMiss hp
  intro h
  rcases hq.2 p h with h | h
  · exact (Nat.ne_of_gt hp.1) h
  · exact hne h

private theorem productBounds {p q : Nat} (hp : Prime p) (hq : Prime q) :
    p < p*q ∧ q < p*q := by
  have a := Nat.mul_lt_mul_of_pos_left hq.1 (Nat.lt_trans (by decide) hp.1)
  have b := Nat.mul_lt_mul_of_pos_left hp.1 (Nat.lt_trans (by decide) hq.1)
  simpa [Nat.mul_comm] using And.intro a b

/-- A separator gives the actual local factor by a single gcd. -/
theorem gcd_of_separator {p q u : Nat} (hp : Prime p) (hq : Prime q) :
    Separates p q u → (Nat.gcd (p*q) u = p ∨ Nat.gcd (p*q) u = q) := by
  rintro (⟨hpu,hqu⟩ | ⟨hqu,hpu⟩)
  · exact Or.inl ((coprimeOfMiss hq hqu).gcd_mul_right_cancel p |>.trans (Nat.gcd_eq_left hpu))
  · exact Or.inr ((coprimeOfMiss hp hpu).gcd_mul_left_cancel q |>.trans (Nat.gcd_eq_left hqu))

/-- Exact one-entry criterion for a product of two distinct primes. -/
theorem gcd_proper_iff {p q u : Nat} (hp : Prime p) (hq : Prime q) (hne : p ≠ q) :
    (1 < Nat.gcd (p*q) u ∧ Nat.gcd (p*q) u < p*q) ↔ Separates p q u := by
  have hc := distinctCoprime hp hq hne
  constructor
  · intro hg
    by_cases hpu : p ∣ u <;> by_cases hqu : q ∣ u
    · have h := Nat.gcd_eq_left (hc.mul_dvd_of_dvd_of_dvd hpu hqu)
      omega
    · exact Or.inl ⟨hpu,hqu⟩
    · exact Or.inr ⟨hqu,hpu⟩
    · have h : Nat.gcd (p*q) u = 1 := (coprimeOfMiss hp hpu).mul_left (coprimeOfMiss hq hqu)
      omega
  · intro h
    rcases gcd_of_separator hp hq h with g | g
    · rw [g]; exact ⟨hp.1,(productBounds hp hq).1⟩
    · rw [g]; exact ⟨hq.1,(productBounds hp hq).2⟩

inductive Tree where
  | leaf (value : Nat)
  | branch (left right : Tree)
  deriving Repr

/-- The cache is compiled bottom-up, with its product stored at each branch. -/
inductive Cache where
  | leaf (product : Nat)
  | branch (product : Nat) (left right : Cache)
  deriving Repr

def Cache.value : Cache → Nat
  | .leaf x | .branch x _ _ => x

def clean (n x : Nat) : Nat := if x%n=0 then 1 else x%n

def compile (n : Nat) : Tree → Cache
  | .leaf x => .leaf (clean n x)
  | .branch l r =>
    let a := compile n l
    let b := compile n r
    .branch ((a.value*b.value)%n) a b

def someLeaf (P : Nat → Prop) : Tree → Prop
  | .leaf x => P x
  | .branch l r => someLeaf P l ∨ someLeaf P r

/-- Return the root if it is nonzero. At a zero node, descend into any zero
child. Two nonzero children of a zero node give a raw, pre-gcd crossing. -/
def pivot : Cache → Nat
  | .leaf x => x
  | .branch x l r =>
    if x ≠ 0 then x else if l.value=0 then pivot l else if r.value=0 then pivot r else l.value

private theorem clean_lt {n x : Nat} (hn : 1<n) : clean n x < n := by
  unfold clean
  split <;> first | assumption | exact Nat.mod_lt _ (by omega)

private theorem value_lt {n : Nat} (hn : 1<n) (t : Tree) : (compile n t).value<n := by
  cases t with
  | leaf x => exact clean_lt hn
  | branch l r => exact Nat.mod_lt _ (by omega)

def Proper (n x : Nat) : Prop := 1 < Nat.gcd n x ∧ Nat.gcd n x < n

private theorem gcdMod (n x : Nat) : Nat.gcd n (x%n) = Nat.gcd n x :=
  (Nat.gcd_comm _ _).trans (Nat.gcd_rec n x).symm

private theorem coprimeMod (n x : Nat) : Nat.Coprime n (x%n) ↔ Nat.Coprime n x := by
  unfold Nat.Coprime
  rw [gcdMod]

private theorem properNonunit {n x : Nat} (hn : 1<n) (hx : x%n≠0) :
    Proper n x ↔ ¬Nat.Coprime n x := by
  have hp := Nat.gcd_pos_of_pos_left x (by omega : 0<n)
  have hu := Nat.gcd_le_left x (by omega : 0<n)
  have hne : Nat.gcd n x ≠ n := fun h => hx (Nat.mod_eq_zero_of_dvd (Nat.gcd_eq_left_iff_dvd.mp h))
  unfold Proper Nat.Coprime
  omega

private theorem nonunitZero {n : Nat} (hn : 1<n) : ¬ Nat.Coprime n 0 := by
  simp [Nat.Coprime,Nat.ne_of_gt hn]

private theorem cleaned_iff {n x : Nat} (hn : 1<n) : ¬ Nat.Coprime n (clean n x) ↔ Proper n x := by
  unfold clean
  split
  next h =>
    have hg := Nat.gcd_eq_left (Nat.dvd_of_mod_eq_zero h)
    simp [Proper,hg]
  next h => rw [coprimeMod,properNonunit hn h]

/-- A root is a nonunit precisely when some raw leaf has a proper gcd. -/
theorem root_nonunit_iff {n : Nat} (hn : 1<n) (t : Tree) :
    ¬ Nat.Coprime n (compile n t).value ↔ someLeaf (Proper n) t := by
  induction t with
  | leaf x => exact cleaned_iff hn
  | branch l r il ir =>
    change ¬ Nat.Coprime n (((compile n l).value*(compile n r).value)%n) ↔
      someLeaf (Proper n) l ∨ someLeaf (Proper n) r
    rw [coprimeMod,Nat.coprime_mul_iff_right,← il,← ir]
    grind only

private theorem pivot_correct {n : Nat} (hn : 1<n) (t : Tree) :
    Proper n (pivot (compile n t)) ↔ ¬ Nat.Coprime n (compile n t).value := by
  induction t with
  | leaf x =>
    have h : clean n x ≠ 0 := by unfold clean; split <;> simp_all
    change Proper n (clean n x) ↔ ¬ Nat.Coprime n (clean n x)
    exact properNonunit hn (by rwa [Nat.mod_eq_of_lt (clean_lt hn)])
  | branch l r il ir =>
    let a := (compile n l).value
    let b := (compile n r).value
    have ha_bound : a<n := value_lt hn l
    have hb_bound : b<n := value_lt hn r
    change Proper n (if a*b%n ≠ 0 then a*b%n else
      if a=0 then pivot (compile n l) else if b=0 then pivot (compile n r) else a)
      ↔ ¬ Nat.Coprime n (a*b%n)
    by_cases h : a*b%n=0
    · simp only [h,ne_eq,not_true_eq_false,if_false,nonunitZero hn,not_false_eq_true,iff_true]
      by_cases ha : a=0
      · rw [if_pos ha]
        exact il.mpr (show ¬Nat.Coprime n a by rw [ha]; exact nonunitZero hn)
      · rw [if_neg ha]
        by_cases hb : b=0
        · rw [if_pos hb]
          exact ir.mpr (show ¬Nat.Coprime n b by rw [hb]; exact nonunitZero hn)
        · rw [if_neg hb]
          apply (properNonunit hn (by rwa [Nat.mod_eq_of_lt ha_bound])).mpr
          intro unit
          have hnb := unit.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h)
          exact hb (by simpa only [Nat.mod_eq_of_lt hb_bound] using Nat.mod_eq_zero_of_dvd hnb)
    · rw [if_pos h]
      exact properNonunit hn (by rwa [Nat.mod_mod])

/-- One terminal gcd detects every proper-gcd leaf, with no assumptions about the
factorization of n. At n prime the two equivalent statements are always false. -/
theorem all_moduli {n : Nat} (hn : 1<n) (t : Tree) :
    Proper n (pivot (compile n t)) ↔ someLeaf (Proper n) t :=
  (pivot_correct hn t).trans (root_nonunit_iff hn t)

private theorem leaf_congr {P Q : Nat → Prop} (h : ∀ x, P x ↔ Q x) (t : Tree) :
    someLeaf P t ↔ someLeaf Q t := by
  induction t with
  | leaf x => exact h x
  | branch l r il ir => exact or_congr il ir

/-- Specialization to an arbitrary finite family on two distinct primes.
The leaf criterion is exclusive local vanishing at the two prime divisors. -/
theorem general_sieve {p q : Nat} (hp : Prime p) (hq : Prime q) (hne : p ≠ q) (t : Tree) :
    Proper (p*q) (pivot (compile (p*q) t)) ↔ someLeaf (Separates p q) t :=
  (all_moduli (Nat.lt_trans hp.1 (productBounds hp hq).1) t).trans
    (leaf_congr (fun _ => gcd_proper_iff hp hq hne) t)

/-- On success the terminal gcd equals one of the promised prime factors. -/
theorem decoder {p q : Nat} (hp : Prime p) (hq : Prime q) (hne : p ≠ q) (t : Tree)
    (hit : someLeaf (Separates p q) t) :
    let g := Nat.gcd (p*q) (pivot (compile (p*q) t))
    g = p ∨ g = q :=
  gcd_of_separator hp hq ((gcd_proper_iff hp hq hne).mp ((general_sieve hp hq hne t).mpr hit))

/-- Exact count of zero comparisons in the pivot traversal. -/
def checks : Cache → Nat
  | .leaf _ => 0
  | .branch x l r =>
    if x≠0 then 1 else if l.value=0 then 2+checks l else if r.value=0 then 3+checks r else 3

def depth : Cache → Nat
  | .leaf _ => 0
  | .branch _ l r => 1+max (depth l) (depth r)

/-- After bottom-up compilation, the descent performs at most three zero
comparisons per level. The single terminal gcd is outside this count. -/
theorem checks_le (c : Cache) : checks c ≤ 3*depth c := by
  induction c with
  | leaf x => simp [checks,depth]
  | branch x l r il ir =>
    have hl := Nat.le_max_left (depth l) (depth r)
    have hr := Nat.le_max_right (depth l) (depth r)
    simp only [checks,depth]
    split
    · omega
    · split
      · omega
      · split <;> omega

/-- Streaming decoder. Normalize a globally zero leaf to the multiplicative
identity. Keeping the running accumulator nonzero makes the first saturation
decodable; if saturation never occurs the accumulator is returned at the end. -/
def stream (n a : Nat) : List Nat → Nat
  | [] => a
  | t::ts =>
    let b := (a*clean n t)%n
    if b=0 then a else stream n b ts

private theorem stream_invariant {n : Nat} (hn : 1<n) (ts : List Nat) {a : Nat}
    (ha : a≠0) (ha_lt : a<n) : Proper n (stream n a ts) ↔
      ¬ Nat.Coprime n a ∨ ∃ x, x ∈ ts ∧ Proper n x := by
  induction ts generalizing a with
  | nil =>
    simpa only [stream,List.not_mem_nil,false_and,exists_false,or_false] using
      (properNonunit hn (by rwa [Nat.mod_eq_of_lt ha_lt]))
  | cons t ts ih =>
    let w := clean n t
    have hw : w≠0 := by dsimp [w,clean]; split <;> simp_all
    have hw_lt : w<n := clean_lt hn
    change Proper n (if a*w%n=0 then a else stream n (a*w%n) ts) ↔ _
    by_cases saturated : a*w%n=0
    · rw [if_pos saturated]
      have nonunit : ¬ Nat.Coprime n a := by
        intro unit
        have bad := unit.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero saturated)
        exact hw (by simpa only [Nat.mod_eq_of_lt hw_lt] using Nat.mod_eq_zero_of_dvd bad)
      exact ⟨fun _ => Or.inl nonunit,fun _ => (properNonunit hn
        (by rwa [Nat.mod_eq_of_lt ha_lt])).mpr nonunit⟩
    · rw [if_neg saturated,ih saturated (Nat.mod_lt _ (by omega)),coprimeMod,Nat.coprime_mul_iff_right]
      have hit : ¬Nat.Coprime n w ↔ Proper n t := cleaned_iff hn
      simp only [List.mem_cons]
      constructor
      · rintro (h | ⟨v,hv,hg⟩)
        · by_cases ua : Nat.Coprime n a
          · exact Or.inr ⟨t,Or.inl rfl,hit.mp (fun uw => h ⟨ua,uw⟩)⟩
          · exact Or.inl ua
        · exact Or.inr ⟨v,Or.inr hv,hg⟩
      · rintro (h | ⟨v,he,hg⟩)
        · exact Or.inl (fun pair => h pair.1)
        · rcases he with eq | mem
          · subst v; exact Or.inl (fun pair => hit.mpr hg pair.2)
          · exact Or.inr ⟨v,mem,hg⟩

/-- One-pass, constant-accumulator analogue of all_moduli. -/
theorem stream_all_moduli {n : Nat} (hn : 1<n) (ts : List Nat) :
    Proper n (stream n 1 ts) ↔ ∃ x, x ∈ ts ∧ Proper n x := by
  have h := stream_invariant hn ts (by decide : (1:Nat)≠0) hn
  constructor
  · intro ok
    exact (h.mp ok).resolve_left (fun miss => miss (Nat.coprime_one_right n))
  · intro hit
    exact h.mpr (Or.inr hit)

/-- A one-sided hit, saturation by complementary leaves, and multiple global zeros. -/
example : Nat.gcd 77 (pivot (compile 77 (.branch (.leaf 77) (.leaf 14)))) = 7 ∧
    Nat.gcd 77 (pivot (compile 77 (.branch (.leaf 14) (.leaf 22)))) = 7 ∧
    Nat.gcd 77 (pivot (compile 77 (.branch (.leaf 77) (.leaf 154)))) = 1 := by decide

end GeneralSieve
