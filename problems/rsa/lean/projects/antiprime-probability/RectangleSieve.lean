import BlockSieve

/-! A list of additive translates can be evaluated by one polynomial at many points. -/
namespace Antiprime.RectangleSieve

open BlockSieve

def column (A : List ℕ) (b : ℕ) : List ℕ := A.map (fun a => a+b)

def columnResidue (n : ℕ) (A : List ℕ) (b : ℕ) : ℕ :=
  productMod n (column A b)

/-- Only the first nonunit column is inspected. A full gcd triggers a scan of that column. -/
def findWith (n : ℕ) (A B : List ℕ) (eval : ℕ → ℕ) : Option ℕ :=
  (B.find? (fun b => decide (1 < n.gcd (eval b)))).bind fun b =>
    if n.gcd (eval b) = n then (column A b).findSome? (properGcd n)
    else properGcd n (eval b)

theorem findWith_sound {n d : ℕ} {A B : List ℕ} {eval : ℕ → ℕ}
    (h : findWith n A B eval = some d) : d ∣ n ∧ 1<d ∧ d<n := by
  unfold findWith at h
  cases hf : B.find? (fun b => decide (1 < n.gcd (eval b))) with
  | none => simp [hf] at h
  | some b =>
    simp only [hf,Option.bind_some] at h
    split at h
    · obtain ⟨x,_,hx⟩ := List.exists_of_findSome?_eq_some h
      exact properGcd_sound hx
    · exact properGcd_sound h

private theorem leaf_prime {r : ℕ} (hr : r.Prime) (xs : List ℕ) (hd : r ∣ xs.prod) :
    ∃ x ∈ xs, r ∣ x := by
  induction xs with
  | nil => exact False.elim (hr.not_dvd_one hd)
  | cons a xs ih =>
    rcases hr.dvd_mul.mp hd with ha | hxs
    · exact ⟨a,by simp,ha⟩
    · obtain ⟨x,hx,hdx⟩ := ih hxs
      exact ⟨x,List.mem_cons_of_mem a hx,hdx⟩

private theorem full_column {n : ℕ} (hn : 1<n) (xs : List ℕ)
    (hrange : ∀ x ∈ xs, 0<x ∧ x<n) (hdiv : n ∣ xs.prod) :
    xs.findSome? (properGcd n) ≠ none := by
  let r := n.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrn : r ∣ n := Nat.minFac_dvd _
  obtain ⟨x,hx,hrx⟩ := leaf_prime hr xs (hrn.trans hdiv)
  have xg : r ∣ n.gcd x := Nat.dvd_gcd hrn hrx
  have xge := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left x (by omega : 0<n)) xg
  have ⟨xp,xlt⟩ := hrange x hx
  have gle := Nat.gcd_le_right n xp
  have g1 : 1<n.gcd x := lt_of_lt_of_le hr.one_lt xge
  have gl : n.gcd x<n := lt_of_le_of_lt gle xlt
  intro h
  simpa [properGcd,g1,gl] using (List.findSome?_eq_none_iff.mp h x hx)

/-- Each row is tested by its product residue. All necessary sums lie in (0,n).
A single sum sharing a nonunit gcd guarantees successful proper divisor recovery.
This theorem also applies to composite inputs having more than two prime factors. -/
theorem findWith_complete {n : ℕ} (hn : 1<n) (A B : List ℕ) (eval : ℕ → ℕ)
    (heval : ∀ b ∈ B, eval b = (column A b).prod % n)
    (hrange : ∀ a ∈ A, ∀ b ∈ B, 0<a+b ∧ a+b<n)
    (hit : ∃ a ∈ A, ∃ b ∈ B, 1 < n.gcd (a+b)) :
    ∃ d, findWith n A B eval = some d ∧ d ∣ n ∧ 1<d ∧ d<n := by
  obtain ⟨a,ha,b,hb,hg⟩ := hit
  let d := n.gcd (a+b)
  have hdn : d ∣ n := Nat.gcd_dvd_left _ _
  have hdprod : d ∣ (column A b).prod := (Nat.gcd_dvd_right n (a+b)).trans
    (List.dvd_prod (List.mem_map.mpr ⟨a,ha,rfl⟩ : a+b ∈ column A b))
  have he : d ∣ eval b := by rw [heval b hb]; exact (Nat.dvd_mod_iff hdn).mpr hdprod
  have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left (eval b) (by omega : 0<n)) (Nat.dvd_gcd hdn he)
  have hnon : 1 < n.gcd (eval b) := lt_of_lt_of_le hg hle
  have haveCol : B.find? (fun j => decide (1<n.gcd (eval j))) ≠ none := by
    intro h
    simpa [hnon] using (List.find?_eq_none.mp h b hb)
  obtain ⟨j,hj⟩ := Option.ne_none_iff_exists'.mp haveCol
  have hjB := List.mem_of_find?_eq_some hj
  have hjgood : 1 < n.gcd (eval j) := of_decide_eq_true (List.find?_some (p := fun k : ℕ => decide (1 < n.gcd (eval k))) hj)
  have found : findWith n A B eval ≠ none := by
    unfold findWith
    simp only [hj,Option.bind_some]
    split
    · rename_i hfull
      have hdiv := Nat.gcd_dvd_right n (eval j)
      rw [hfull] at hdiv
      rw [heval j hjB] at hdiv
      apply full_column hn _ _ ((Nat.dvd_mod_iff (dvd_refl n)).mp hdiv)
      intro x hx
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      exact hrange u hu j hjB
    · rename_i hnot
      have hle' := Nat.gcd_le_left (eval j) (by omega : 0<n)
      have hsmall : n.gcd (eval j)<n := by omega
      simp [properGcd,hjgood,hsmall]
  obtain ⟨g,hg'⟩ := Option.ne_none_iff_exists'.mp found
  exact ⟨g,hg',findWith_sound hg'⟩

theorem columnResidue_spec (n : ℕ) (A : List ℕ) (b : ℕ) :
    columnResidue n A b = (column A b).prod % n := productMod_eq ..

/-- Exact classification of successful rectangles, including all full-gcd collisions. -/
theorem succeeds_iff {n : ℕ} (hn : 1<n) (A B : List ℕ) (eval : ℕ → ℕ)
    (heval : ∀ b ∈ B, eval b = (column A b).prod % n)
    (hrange : ∀ a ∈ A, ∀ b ∈ B, 0<a+b ∧ a+b<n) :
    (∃ d, findWith n A B eval = some d) ↔ ∃ a ∈ A, ∃ b ∈ B, 1<n.gcd (a+b) := by
  constructor
  · rintro ⟨d,hd⟩
    unfold findWith at hd
    cases hj : B.find? (fun j => decide (1<n.gcd (eval j))) with
    | none => simp [hj] at hd
    | some j =>
      have hjB := List.mem_of_find?_eq_some hj
      have hjgood : 1<n.gcd (eval j) := of_decide_eq_true
        (List.find?_some (p := fun k : ℕ => decide (1<n.gcd (eval k))) hj)
      let r := (n.gcd (eval j)).minFac
      have hprime : r.Prime := Nat.minFac_prime (by omega)
      have hrg : r ∣ n.gcd (eval j) := Nat.minFac_dvd _
      have hrn := hrg.trans (Nat.gcd_dvd_left n (eval j))
      have hrv := hrg.trans (Nat.gcd_dvd_right n (eval j))
      rw [heval j hjB] at hrv
      obtain ⟨x,hx,hrx⟩ := leaf_prime hprime _ ((Nat.dvd_mod_iff hrn).mp hrv)
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      have hg := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left (a+j) (by omega : 0<n))
        (Nat.dvd_gcd hrn hrx)
      exact ⟨a,ha,j,hjB,hprime.one_lt.trans_le hg⟩
  · intro hit
    obtain ⟨d,hd,_,_,_⟩ := findWith_complete hn A B eval heval hrange hit
    exact ⟨d,hd⟩

/-- The sole column has gcd 35 with the input, while its first leaf returns 5. -/
theorem full_collision_example :
    Nat.gcd 35 (columnResidue 35 [5,7] 0) = 35 ∧
    findWith 35 [5,7] [0] (columnResidue 35 [5,7]) = some 5 := by decide

end Antiprime.RectangleSieve
