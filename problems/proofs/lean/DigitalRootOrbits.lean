import Std

/-! Iteration of Alexandre Wajnberg's A113018 and A113019.
Ivan N. Ianakiev classified the first map's fixed points (A246605).
Kenta Kitamura identified the third fixed point of the second map.
Orbit proof and formalization by Dominic Aziz Dabish with Codex. -/
namespace DigitalRootOrbits

def length (n : Nat) : Nat :=
  if n < 10 then 1 else length (n / 10) + 1
termination_by n
decreasing_by omega

def root (n : Nat) : Nat := if n = 0 then 0 else (n - 1) % 9 + 1
def forward (n : Nat) := root n ^ length n
def reverse (n : Nat) := length n ^ root n

def walk (f : Nat → Nat) : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => walk f k (f n)

def forwardFixed : List Nat :=
  List.range 10 ++ [2401, 8^3, 8^5, 8^7, 8^9] ++
    (List.range 20).map (fun k => 9^(k+2))
def reverseFixed : List Nat := [1, 32, 387420489]

private theorem lengthBounds (n : Nat) :
    0 < length n ∧ (0 < n → 10 ^ (length n - 1) ≤ n) := by
  rw [length.eq_def]
  split
  next h => simp; omega
  next h =>
    obtain ⟨hd, hlo⟩ := lengthBounds (n / 10)
    have low := hlo (by omega)
    have hp : 10 ^ length (n / 10) = 10 ^ (length (n / 10) - 1) * 10 := by
      rw [← Nat.pow_succ]; congr 1; omega
    simp only [Nat.add_sub_cancel]
    omega
termination_by n
decreasing_by omega

private theorem forwardGap (k : Nat) : 9 ^ (22+k) < 10 ^ (21+k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.add_succ, Nat.add_succ, Nat.pow_succ, Nat.pow_succ]; omega

private theorem reverseGap (k : Nat) : (22+k)^9 < 10^(21+k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h := Nat.pow_le_pow_left (show 4*((22+k)+1) ≤ 5*(22+k) by omega) 9
    rw [Nat.mul_pow, Nat.mul_pow] at h
    change 262144*((22+k)+1)^9 ≤ 1953125*(22+k)^9 at h
    rw [Nat.add_succ, Nat.add_succ, Nat.pow_succ 10 (21+k)]
    change (22+k+1)^9 < 10^(21+k)*10
    omega

private theorem smallRoot (n : Nat) : root n < 10 := by
  unfold root; split <;> omega

private theorem descent (n : Nat) (h : 22 ≤ length n) :
    forward n < n ∧ reverse n < n := by
  have hn : 0 < n := by
    by_cases hz : n = 0
    · subst n; have : length 0 = 1 := by rw [length.eq_def]; decide
      omega
    · omega
  have hlo := (lengthBounds n).2 hn
  let k := length n - 22
  have hd : length n = 22+k := by dsimp [k]; omega
  have hd' : length n - 1 = 21+k := by omega
  have hr := smallRoot n
  have hf := Nat.pow_le_pow_left (show root n ≤ 9 by omega) (length n)
  have hg := Nat.pow_le_pow_right (show 0 < length n from (lengthBounds n).1)
    (show root n ≤ 9 by omega)
  have fGap := forwardGap k
  have gGap := reverseGap k
  rw [← hd] at fGap gGap
  rw [← hd'] at fGap gGap
  unfold forward reverse; omega

private def targets (fixed : List Nat) (a b n : Nat) : Bool :=
  fixed.contains n || n == a || n == b

set_option maxRecDepth 3000 in
private theorem forwardTable : ∀ (r : Fin 10) (d : Fin 22),
    targets forwardFixed 16 49 (walk forward 6 (r.val ^ d.val)) = true := by
  decide +kernel

set_option maxRecDepth 3000 in
private theorem reverseTable : ∀ (r : Fin 10) (d : Fin 22),
    targets reverseFixed 43046721 134217728 (walk reverse 12 (d.val ^ r.val)) = true := by
  decide +kernel

private theorem eventual (f : Nat → Nat) (fixed : List Nat) (a b steps : Nat)
    (down : ∀ n, 22 ≤ length n → f n < n)
    (table : ∀ n, length n < 22 → targets fixed a b (walk f steps (f n)) = true)
    (n : Nat) : ∃ k, targets fixed a b (walk f k n) = true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : length n < 22
    · exact ⟨steps+1, table n h⟩
    · obtain ⟨k, hk⟩ := ih (f n) (down n (by omega))
      exact ⟨k+1, hk⟩

/-- Every A113018 orbit reaches one of the listed fixed points or its unique two-cycle. -/
theorem forward_orbits (n : Nat) : ∃ k, let v := walk forward k n
    v ∈ forwardFixed ∨ v = 16 ∨ v = 49 := by
  obtain ⟨k,h⟩ := eventual forward forwardFixed 16 49 6
    (fun n h => (descent n h).1)
    (fun n h => forwardTable ⟨_,smallRoot n⟩ ⟨_,h⟩) n
  exact ⟨k, by simpa [targets, or_assoc] using h⟩

/-- Every A113019 orbit reaches one of the listed fixed points or its unique two-cycle. -/
theorem reverse_orbits (n : Nat) : ∃ k, let v := walk reverse k n
    v ∈ reverseFixed ∨ v = 43046721 ∨ v = 134217728 := by
  obtain ⟨k,h⟩ := eventual reverse reverseFixed 43046721 134217728 12
    (fun n h => (descent n h).2)
    (fun n h => reverseTable ⟨_,smallRoot n⟩ ⟨_,h⟩) n
  exact ⟨k, by simpa [targets, or_assoc] using h⟩

theorem endpoints :
    (∀ x ∈ forwardFixed, forward x = x) ∧ forward 16 = 49 ∧ forward 49 = 16 ∧
    (∀ x ∈ reverseFixed, reverse x = x) ∧ reverse 43046721 = 134217728 ∧
    reverse 134217728 = 43046721 := by decide +kernel

#print axioms forward_orbits
#print axioms reverse_orbits
#print axioms endpoints
end DigitalRootOrbits
