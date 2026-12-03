import Std

/-!
# Support of the XOR of two binary addends with a fixed modular sum

By Dom the Developer.

Source: "Carry runs", section 4, in
`problems/rsa/artifacts/sawtooth/carry-runs/PROOFS.md`.
Bit lists put the most significant bit at the head. The recursions process
the tail first, so the carry starts at the least significant column.
Leading zeroes are retained. Arithmetic at the top column is modulo the
word width: the outgoing carry from that column is unrestricted.
-/

namespace Research.CarrySupport

/-- A binary column with known sum bit can keep its incoming carry,
or switch it when the incoming carry equals the sum bit. -/
def Allowed (bit incoming outgoing : Bool) : Prop :=
  incoming = bit ∨ outgoing = incoming

theorem allowed_iff_full_adder (bit incoming outgoing : Bool) :
    Allowed bit incoming outgoing ↔ ∃ x y : Bool,
      x.toNat + y.toNat + incoming.toNat = bit.toNat + 2 * outgoing.toNat := by
  cases bit <;> cases incoming <;> cases outgoing <;>
    simp [Allowed, Bool.exists_bool]

theorem xor_of_full_adder (x y bit incoming outgoing : Bool)
    (h : x.toNat + y.toNat + incoming.toNat = bit.toNat + 2 * outgoing.toNat) :
    (x ^^ y) = (bit ^^ incoming) := by
  revert h
  cases x <;> cases y <;> cases bit <;> cases incoming <;> cases outgoing <;> decide

/-- Entries list the incoming carries at each processed column; `last`
is the outgoing carry of the highest processed column. -/
def LegalTrace : List Bool → Bool → List Bool → Prop
  | [], last, trace => last = false ∧ trace = []
  | bit :: bits, last, prior :: rest =>
      Allowed bit prior last ∧ LegalTrace bits prior rest
  | _ :: _, _, [] => False

/-- All carry paths, indexed by their final carry. -/
def paths : List Bool → Bool → List (List Bool)
  | [], false => [[]]
  | [], true => []
  | bit :: bits, last =>
      let low := (paths bits false).map (false :: ·)
      let high := (paths bits true).map (true :: ·)
      match bit, last with
      | false, false => low
      | true, true => high
      | _, _ => low ++ high

theorem mem_paths_iff (bits : List Bool) (last : Bool) (trace : List Bool) :
    trace ∈ paths bits last ↔ LegalTrace bits last trace := by
  induction bits generalizing last trace with
  | nil => cases last <;> simp [paths, LegalTrace]
  | cons bit bits ih =>
    cases trace with
    | nil => cases bit <;> cases last <;> simp [paths, LegalTrace]
    | cons b trace =>
      cases bit <;> cases last <;> cases b <;>
        simp [paths, LegalTrace, Allowed, ih]

private theorem map_nodup_of_inj {α β : Type} (f : α → β)
    (inj : ∀ a b, f a = f b → a = b) {xs : List α} (h : xs.Nodup) :
    (xs.map f).Nodup := by
  apply List.pairwise_map.mpr
  exact h.imp (fun {a b} ne eq => ne (inj a b eq))

private theorem tagged_nodup {xs ys : List (List Bool)}
    (hx : xs.Nodup) (hy : ys.Nodup) :
    (xs.map (false :: ·) ++ ys.map (true :: ·)).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨map_nodup_of_inj _ (by simp) hx, map_nodup_of_inj _ (by simp) hy, ?_⟩
  intro a ha b hb
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
  simp

theorem paths_nodup (bits : List Bool) (last : Bool) : (paths bits last).Nodup := by
  induction bits generalizing last with
  | nil => cases last <;> simp [paths]
  | cons bit bits ih =>
    cases bit <;> cases last <;> simp only [paths]
    · exact map_nodup_of_inj _ (by simp) (ih false)
    · exact tagged_nodup (ih false) (ih true)
    · exact tagged_nodup (ih false) (ih true)
    · exact map_nodup_of_inj _ (by simp) (ih true)

/-- XOR with the public prefix, retaining any unmasked word suffix.
On the equal-length words of a carry trace this is componentwise XOR. -/
def mask : List Bool → List Bool → List Bool
  | [], word => word
  | _ :: _, [] => []
  | b :: bits, x :: xs => (b ^^ x) :: mask bits xs

theorem mask_involutive (bits word : List Bool) : mask bits (mask bits word) = word := by
  induction bits generalizing word with
  | nil => rfl
  | cons b bits ih =>
    cases word with
    | nil => rfl
    | cons x xs => cases b <;> cases x <;> simp [mask, ih]

/-- Possible complete XOR words, with no constraint on the final outgoing carry. -/
def words (top : Bool) (bits : List Bool) : List (List Bool) :=
  ((paths bits false).map (false :: ·) ++ (paths bits true).map (true :: ·)).map
    (mask (top :: bits))

theorem words_nodup (top : Bool) (bits : List Bool) : (words top bits).Nodup := by
  apply map_nodup_of_inj
  · intro x y h
    simpa only [mask_involutive] using congrArg (mask (top :: bits)) h
  · exact tagged_nodup (paths_nodup bits false) (paths_nodup bits true)

theorem mem_words_iff (top : Bool) (bits w : List Bool) :
    w ∈ words top bits ↔ ∃ c trace, LegalTrace bits c trace ∧
      mask (top :: bits) (c :: trace) = w := by
  simp only [words, List.mem_map, List.mem_append, ← mem_paths_iff]
  constructor
  · rintro ⟨_, (⟨t,h,rfl⟩ | ⟨t,h,rfl⟩), eq⟩
    · exact ⟨false, t, h, eq⟩
    · exact ⟨true, t, h, eq⟩
  · rintro ⟨c,t,h,eq⟩
    cases c
    · exact ⟨false :: t, Or.inl ⟨t,h,rfl⟩, eq⟩
    · exact ⟨true :: t, Or.inr ⟨t,h,rfl⟩, eq⟩

/-- A relation word supplied by two addend bits at every column, starting
with no carry. The index records the carry above the highest processed bit. -/
inductive Columns : List Bool → Bool → List Bool → Prop where
  | nil : Columns [] false []
  | cons {bits w : List Bool} {incoming outgoing bit x y : Bool}
      (lower : Columns bits incoming w)
      (sum : x.toNat + y.toNat + incoming.toNat = bit.toNat + 2 * outgoing.toNat) :
      Columns (bit :: bits) outgoing ((x ^^ y) :: w)

theorem columns_iff_trace (bits : List Bool) (last : Bool) (w : List Bool) :
    Columns bits last w ↔ ∃ trace, LegalTrace bits last trace ∧ mask bits trace = w := by
  constructor
  · intro hc
    induction hc with
    | nil => exact ⟨[], ⟨rfl, rfl⟩, rfl⟩
    | @cons bits w incoming outgoing bit x y _ sum ih =>
      obtain ⟨trace, h, rfl⟩ := ih
      refine ⟨incoming :: trace, ⟨(allowed_iff_full_adder ..).mpr ⟨x,y,sum⟩,h⟩, ?_⟩
      simp [mask, xor_of_full_adder _ _ _ _ _ sum]
  · rintro ⟨trace, h, rfl⟩
    induction bits generalizing last trace with
    | nil =>
      obtain ⟨rfl,rfl⟩ := h
      exact .nil
    | cons bit bits ih =>
      cases trace with
      | nil => exact False.elim h
      | cons incoming trace =>
        obtain ⟨allow, lower⟩ := h
        obtain ⟨x,y,sum⟩ := (allowed_iff_full_adder _ _ _).mp allow
        change Columns _ _ ((bit ^^ incoming) :: _)
        rw [← xor_of_full_adder _ _ _ _ _ sum]
        exact .cons (ih incoming trace lower) sum

theorem mem_words_iff_columns (top : Bool) (bits w : List Bool) :
    w ∈ words top bits ↔ ∃ out, Columns (top :: bits) out w := by
  rw [mem_words_iff]
  constructor
  · rintro ⟨c, t, h, eq⟩
    exact ⟨c, (columns_iff_trace ..).mpr ⟨c :: t, ⟨Or.inr rfl,h⟩, eq⟩⟩
  · rintro ⟨out, hc⟩
    obtain ⟨trace,h,eq⟩ := (columns_iff_trace ..).mp hc
    cases trace with
    | nil => exact False.elim h
    | cons c t => exact ⟨c,t,h.2,eq⟩

def update (bit : Bool) (c : Nat × Nat) : Nat × Nat :=
  if bit then (c.1 + c.2, c.2) else (c.1, c.1 + c.2)

def counts : List Bool → Nat × Nat
  | [] => (1, 0)
  | bit :: bits => update bit (counts bits)

theorem lengths_paths (bits : List Bool) :
    ((paths bits false).length, (paths bits true).length) = counts bits := by
  induction bits with
  | nil => rfl
  | cons bit bits ih =>
    cases bit <;> simp [counts, update, ← ih, paths]

/-- The number of distinct feasible relation words. -/
def support (bits : List Bool) : Nat := (counts bits).1 + (counts bits).2

theorem length_words (top : Bool) (bits : List Bool) :
    (words top bits).length = support bits := by
  simp [words, support, ← lengths_paths]

/-- Stern's pair calculated from the binary expansion of its index. -/
def sternPair (n : Nat) : Nat × Nat :=
  if n = 0 then (0, 1)
  else
    let p := sternPair (n / 2)
    if n % 2 = 0 then (p.1, p.1 + p.2) else (p.1 + p.2, p.2)
termination_by n
decreasing_by omega

theorem sternPair_zero : sternPair 0 = (0, 1) := by rw [sternPair.eq_def]; simp

theorem sternPair_even (n : Nat) :
    sternPair (2*n) = ((sternPair n).1, (sternPair n).1 + (sternPair n).2) := by
  by_cases h : n = 0
  · subst n; simp [sternPair_zero]
  · have hn : 2*n ≠ 0 := by omega
    rw [sternPair.eq_def (2*n)]
    simp [hn]

theorem sternPair_odd (n : Nat) :
    sternPair (2*n+1) = ((sternPair n).1 + (sternPair n).2, (sternPair n).2) := by
  rw [sternPair.eq_def (2*n+1)]
  have hd : (2*n+1)/2 = n := by omega
  have hr : (2*n+1)%2 = 1 := by omega
  simp [hd, hr]

theorem sternPair_adjacent (n : Nat) : (sternPair n).2 = (sternPair (n+1)).1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    let k := n / 2
    by_cases h : n % 2 = 0
    · have eq : n = 2*k := by dsimp [k]; omega
      rw [eq, sternPair_even, sternPair_odd]
    · have eq : n = 2*k+1 := by dsimp [k]; omega
      have hk : k < n := by dsimp [k]; omega
      have eq2 : n+1 = 2*(k+1) := by omega
      rw [eq2, eq, sternPair_odd, sternPair_even]
      exact ih k hk

def stern (n : Nat) : Nat := (sternPair n).1

theorem stern_zero : stern 0 = 0 := by simp [stern, sternPair_zero]
theorem stern_one : stern 1 = 1 := by
  change (sternPair (2 * 0 + 1)).1 = 1
  rw [sternPair_odd, sternPair_zero]
  rfl

theorem stern_even (n : Nat) : stern (2*n) = stern n := by
  simp [stern, sternPair_even]

theorem stern_odd (n : Nat) : stern (2*n+1) = stern n + stern (n+1) := by
  simp [stern, sternPair_odd, sternPair_adjacent n]

/-- Complement the public bits in their processing order (low to high) and
parse the resulting bit string most significant first. -/
def index : List Bool → Nat
  | [] => 0
  | bit :: bits => 2 * index bits + (!bit).toNat

theorem counts_stern (bits : List Bool) :
    counts bits = (stern (index bits + 1), stern (index bits)) := by
  induction bits with
  | nil => simp [counts, index, stern_zero, stern_one]
  | cons bit bits ih =>
    cases bit
    · simp only [index, counts, update, ih]
      change (_, _) = (stern (2 * index bits + 1 + 1), stern (2 * index bits + 1))
      rw [show 2 * index bits + 1 + 1 = 2 * (index bits + 1) by omega, stern_even, stern_odd]
      simp [Nat.add_comm]
    · simp [index, counts, update, ih, stern_even, stern_odd]
      exact Nat.add_comm _ _

theorem support_stern (bits : List Bool) : support bits = stern (2 * index bits + 1) := by
  rw [stern_odd]; simp [support, counts_stern, Nat.add_comm]

/-- F₀=0, F₁=1. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib n + fib (n+1)

theorem sorted_counts_bound (bits : List Bool) :
    let c := counts bits
    min c.1 c.2 ≤ fib bits.length ∧ max c.1 c.2 ≤ fib (bits.length+1) := by
  induction bits with
  | nil => decide
  | cons bit bits ih =>
    cases bit <;> simp only [counts, update, Bool.false_eq_true, ↓reduceIte,
      List.length_cons, Nat.min_def, Nat.max_def] at ih ⊢ <;>
      rw [show bits.length + 1 + 1 = bits.length + 2 by omega, fib] <;>
      split at ih <;> split <;> omega

theorem support_le_fib (bits : List Bool) : support bits ≤ fib (bits.length+2) := by
  have h := sorted_counts_bound bits
  simp only [Nat.min_def, Nat.max_def] at h
  rw [fib]; unfold support
  split at h <;> omega

/-- Choose a bit keeping the larger coordinate at each step. -/
def extremal : Nat → List Bool
  | 0 => []
  | n+1 =>
      let bits := extremal n
      ((counts bits).1 < (counts bits).2) :: bits

theorem extremal_length (n : Nat) : (extremal n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [extremal, ih]

theorem extremal_counts (n : Nat) :
    let c := counts (extremal n)
    (c.1 = fib n ∧ c.2 = fib (n+1)) ∨ (c.2 = fib n ∧ c.1 = fib (n+1)) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [extremal, counts, update, decide_eq_true_eq]
    rw [show n+1+1=n+2 by omega, fib]
    have mono : fib n ≤ fib (n+1) := by cases n <;> simp [fib]
    rcases ih with ⟨h1,h2⟩ | ⟨h2,h1⟩ <;> simp only [h1,h2]
    all_goals split <;> simp_all [Nat.add_comm] <;> omega

theorem support_max_attained (n : Nat) :
    (extremal n).length = n ∧ support (extremal n) = fib (n+2) := by
  refine ⟨extremal_length n, ?_⟩
  rcases extremal_counts n with ⟨h1,h2⟩ | ⟨h2,h1⟩ <;>
    simp [support, fib, h1, h2, Nat.add_comm]

/-- Sum the support over all choices of the next `n` public bits. -/
def sumExtensions : Nat → List Bool → Nat
  | 0, bits => support bits
  | n+1, bits => sumExtensions n (false :: bits) + sumExtensions n (true :: bits)

theorem next_support_sum (bits : List Bool) :
    support (false :: bits) + support (true :: bits) = 3 * support bits := by
  simp [support, counts, update]
  omega

theorem sum_extensions_eq (n : Nat) (bits : List Bool) :
    sumExtensions n bits = 3^n * support bits := by
  induction n generalizing bits with
  | zero => simp [sumExtensions]
  | succ n ih =>
    rw [sumExtensions, ih, ih, ← Nat.mul_add, next_support_sum, Nat.pow_succ, Nat.mul_assoc]

/-- The full row has total support 3ⁿ. Its average over uniformly
distributed `n`-bit public words is consequently 3ⁿ / 2ⁿ. -/
theorem row_support_sum (n : Nat) : sumExtensions n [] = 3^n := by
  simp [sum_extensions_eq, support, counts]

end Research.CarrySupport
