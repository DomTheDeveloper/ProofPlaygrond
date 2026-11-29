import FactoringLean.Pascal

namespace FactoringLean.Search

structure Result where
  point : ℕ
  probes : List (ℕ × Bool)
deriving Repr

/-- Bisect a block of length 2^depth. Each recorded bit is computed exactly once. -/
def bisect (ask : ℕ → Bool) (lo : ℕ) : ℕ → Result
  | 0 => ⟨lo, []⟩
  | d+1 =>
    let mid := lo + 2^d - 1
    let bit := ask mid
    let rest := bisect ask (if bit then lo else mid+1) d
    ⟨rest.point, (mid,bit)::rest.probes⟩

theorem query_count (ask : ℕ → Bool) (lo d : ℕ) : (bisect ask lo d).probes.length = d := by
  induction d generalizing lo with
  | zero => rfl
  | succ d ih => simp [bisect, ih]

/-- Bits may be inconsistent or adversarial within the strip of radius E. -/
def WithinBand (ask : ℕ → Bool) (q E : ℕ) : Prop :=
  ∀ t, (ask t = true → q ≤ t+E) ∧ (ask t = false → t < q+E)

theorem bisect_error {ask : ℕ → Bool} {q E : ℕ} (ha : WithinBand ask q E)
    (lo d : ℕ) (hlo : lo ≤ q+E) (hhi : q < lo+2^d+E) :
    (bisect ask lo d).point ≤ q+E ∧ q ≤ (bisect ask lo d).point+E := by
  induction d generalizing lo with
  | zero => simpa [bisect] using And.intro hlo (show q ≤ lo+E by simp at hhi; omega)
  | succ d ih =>
    have hpow : 0 < 2^d := by positivity
    rw [pow_succ] at hhi
    let mid := lo+2^d-1
    cases hbit : ask mid with
    | false =>
      have hmid := (ha mid).2 hbit
      have hrec := ih (mid+1) (by omega) (by dsimp [mid]; omega)
      simpa only [bisect, ← show mid = lo+2^d-1 from rfl, hbit, Bool.false_eq_true,
        ↓reduceIte] using hrec
    | true =>
      have hmid := (ha mid).1 hbit
      have hrec := ih lo hlo (by dsimp [mid] at hmid; omega)
      simpa only [bisect, ← show mid = lo+2^d-1 from rfl, hbit, ↓reduceIte] using hrec

def depth (N : ℕ) : ℕ := Nat.clog 2 (N.sqrt+1)

/-- Clamp to the interval on which the Pascal direction is certified. -/
def publicSearch (N : ℕ) : Result :=
  let K := N.sqrt
  bisect (fun t => if K ≤ t then true else direction N t) 0 (depth N)

theorem publicSearch_correct {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq2 : 2 < q)
    (hlt : q < p) (hb : p < 2*q) :
    (publicSearch (p*q)).point = q ∧ (publicSearch (p*q)).probes.length = depth (p*q) := by
  let N := p*q
  let ask := fun t => if N.sqrt ≤ t then true else direction N t
  have hqK : q ≤ N.sqrt := (factor_sqrt_bounds hq.pos hlt).1
  have ha : WithinBand ask q 0 := by
    intro t
    by_cases h : N.sqrt ≤ t
    · simp [ask,h,le_trans hqK h]
    · have hbit := balanced_direction hp hq hq2 hlt hb (le_of_not_ge h)
      simp only [ask,ite_eq_right h, Nat.add_zero]
      exact ⟨hbit.mp, fun hf => by by_contra! hge; change direction (p*q) t = false at hf; rw [hbit.mpr hge] at hf; contradiction⟩
  have hk : N.sqrt + 1 ≤ 2^(depth N) := (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl
  have h := bisect_error ha 0 (depth N) (by omega) (by omega)
  exact ⟨by change (bisect ask 0 (depth N)).point = q; omega, query_count ..⟩

/-- Enumerate the residue class over the quotient indices touched by the uncertainty interval. -/
def grid (center E M r : ℕ) : List ℕ :=
  let first := (center-E)/M
  let last := (center+E)/M
  (List.range (last-first+1)).map fun i => (first+i)*M+r%M

theorem grid_contains {center E M r q : ℕ} (hl : center ≤ q+E) (hu : q ≤ center+E)
    (hr : r%M=q%M) : q ∈ grid center E M r := by
  have h₁ := Nat.div_le_div_right (c := M) (show center-E ≤ q by omega)
  have h₂ := Nat.div_le_div_right (c := M) hu
  apply List.mem_map.mpr
  refine ⟨q/M - (center-E)/M, List.mem_range.mpr (by omega), ?_⟩
  rw [Nat.add_sub_of_le h₁,hr,Nat.mul_comm]
  exact Nat.div_add_mod ..

theorem grid_size (center E M r : ℕ) (hM : 0 < M) :
    (grid center E M r).length ≤ (2*E)/M+2 := by
  simp only [grid, List.length_map, List.length_range]
  have hh : center+E ≤ (center-E)+2*E := by omega
  have h := Nat.div_le_div_right (c := M) hh
  rw [Nat.add_div (a := center-E) (b := 2*E) hM] at h
  have horder := Nat.div_le_div_right (c := M) (show center-E ≤ center+E by omega)
  split at h <;> omega

/-- End-to-end candidate guarantee for noisy comparisons and a supplied low residue. -/
theorem noisy_list {ask : ℕ → Bool} {q E M r D : ℕ}
    (ha : WithinBand ask q E) (hq : q < 2^D) (hM : 0 < M) (hr : r%M = q%M) :
    let result := bisect ask 0 D
    result.probes.length = D ∧ q ∈ grid result.point E M r ∧
      (grid result.point E M r).length ≤ (2*E)/M + 2 := by
  obtain ⟨hl,hu⟩ := bisect_error ha 0 D (by omega) (by omega)
  exact ⟨query_count .., grid_contains hl hu hr, grid_size _ _ _ _ hM⟩

end FactoringLean.Search
