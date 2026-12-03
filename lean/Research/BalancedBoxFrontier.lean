import Reverse.TreeStructure

/-!
# The balanced reverse-multiplication frontier after interval pruning

Author: Dom the Developer

For odd targets, bounding possible products using their least and greatest
values in a balanced factor box still admits one branch for every odd residue
of the first factor at the depth chosen below. The witnesses for the two ends
of the product interval may differ. Explicitly listing these branches costs
at least their number of entries. This concerns only this interval test.
-/

namespace Research.BalancedBoxFrontier

open ReverseRoutes.Structure

/-- The public dyadic size window. Consecutive windows share an endpoint. -/
def Window (N M : Int) : Prop := 256 * M ^ 2 ≤ N ∧ N < 1024 * M ^ 2

/-- Sorted factor candidates with a ratio at most two and public size bounds. -/
def InBox (M x y : Int) : Prop :=
  8 * M ≤ x ∧ x < 32 * M ∧ 16 * M ≤ y ∧ y < 64 * M ∧ x ≤ y ∧ y ≤ 2 * x

/-- All positive balanced factors of an input in this window lie in the box. -/
theorem factors_in_box {M p q : Int} (hM : 0 < M) (hp : 0 < p)
    (hpq : p ≤ q) (hbal : q ≤ 2 * p) (hwin : Window (p * q) M) :
    InBox M p q := by
  obtain ⟨hl, hu⟩ := hwin
  have hq : 0 < q := by omega
  have hM2 : 0 < M ^ 2 := Int.pow_pos hM
  have hpu : p < 32*M := by
    by_cases h : 32*M ≤ p
    · have b := Int.mul_le_mul h (show 32*M ≤ q by omega) (show 0 ≤ 32*M by omega) (show 0 ≤ p by omega)
      rw [show (32*M)*(32*M) = 1024*M^2 by grind] at b
      omega
    · omega
  refine ⟨?_, hpu, ?_, by omega, hpq, hbal⟩
  · by_cases h : p ≤ 8*M
    · have b := Int.mul_le_mul h (show q ≤ 16*M by omega) (show 0 ≤ q by omega) (show 0 ≤ 8*M by omega)
      rw [show (8*M)*(16*M) = 128*M^2 by grind] at b
      omega
    · omega
  · by_cases h : q < 16*M
    · have b := Int.mul_le_mul (show p ≤ 16*M by omega) (show q ≤ 16*M-1 by omega)
          (show 0 ≤ q by omega) (show 0 ≤ 16*M by omega)
      rw [show (16*M)*(16*M-1) = 256*M^2-16*M by grind] at b
      omega
    · omega

def Lift (M a b x y : Int) : Prop :=
  InBox M x y ∧ x % M = a ∧ y % M = b

/-- The branch passes congruence and its attainable products bracket the target. -/
def Survives (N M a b : Int) : Prop :=
  0 ≤ a ∧ a < M ∧ a % 2 = 1 ∧ 0 ≤ b ∧ b < M ∧ b % 2 = 1 ∧
    (a * b) % M = N % M ∧
    (∃ x y, Lift M a b x y ∧ x * y ≤ N) ∧
    (∃ x y, Lift M a b x y ∧ N ≤ x * y)

private theorem aligned_mod (c M a : Int) (ha : 0 ≤ a) (haM : a < M) :
    (c * M + a) % M = a := by
  rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt ha haM]

private theorem brackets {N M a b : Int} (hm : 0 < M)
    (ha : 0 ≤ a) (haM : a < M) (hb : 0 ≤ b) (hbM : b < M) (hw : Window N M) :
    (∃ x y, Lift M a b x y ∧ x * y ≤ N) ∧
    (∃ x y, Lift M a b x y ∧ N ≤ x * y) := by
  obtain ⟨hl, hu⟩ := hw
  have hM2 : 0 < M^2 := Int.pow_pos hm
  constructor
  · refine ⟨9 * M + a, 16 * M + b, ⟨?_, aligned_mod _ _ _ ha haM,
      aligned_mod _ _ _ hb hbM⟩, ?_⟩
    · unfold InBox
      omega
    · have h := Int.mul_le_mul (show 9 * M + a ≤ 10 * M by omega)
          (show 16 * M + b ≤ 17 * M by omega) (by omega) (by omega)
      rw [show (10*M)*(17*M) = 170*M^2 by grind] at h
      omega
  · refine ⟨31 * M + a, 60 * M + b, ⟨?_, aligned_mod _ _ _ ha haM,
      aligned_mod _ _ _ hb hbM⟩, ?_⟩
    · unfold InBox
      omega
    · have h := Int.mul_le_mul (show 31 * M ≤ 31 * M + a by omega)
          (show 60 * M ≤ 60 * M + b by omega) (by omega) (by omega)
      rw [show (31*M)*(60*M) = 1860*M^2 by grind] at h
      omega

theorem survives_iff {N a b : Int} {k : Nat} (hk : 0 < k) (hN : N % 2 = 1)
    (hw : Window N (modulus k)) :
    Survives N (modulus k) a b ↔
      0 ≤ a ∧ a < modulus k ∧ a % 2 = 1 ∧ b = partner N k a := by
  constructor
  · rintro ⟨ha, haM, hao, hb, hbM, _, hc, _⟩
    have hb' := (partner_unique N k a b hao).mp hc
    rw [Int.emod_eq_of_lt hb hbM] at hb'
    exact ⟨ha, haM, hao, hb'⟩
  · rintro ⟨ha, haM, hao, rfl⟩
    obtain ⟨hb, hbM⟩ := partner_bounds N k a
    exact ⟨ha, haM, hao, hb, hbM, partner_odd N k a hk hN hao,
      partner_correct N k a hao, brackets (modulus_pos k) ha haM hb hbM hw⟩

/-- An explicit finite index and its inverse for all retained pairs. -/
structure BranchIndex (N M : Int) (count : Nat) where
  branch : Fin count → {s : Int × Int // Survives N M s.1 s.2}
  index : {s : Int × Int // Survives N M s.1 s.2} → Fin count
  index_branch : ∀ i, index (branch i) = i
  branch_index : ∀ s, branch (index s) = s

/-- An exact bijection at depth r+1 gives one surviving branch per odd residue. -/
def survivorsEquiv (N : Int) (r : Nat) (hN : N % 2 = 1)
    (hw : Window N (modulus (r+1))) :
    BranchIndex N (modulus (r+1)) (2^r) := by
  have hM : modulus (r+1) = 2 * ((2^r : Nat) : Int) := by
    simp [modulus, Int.pow_succ, Int.mul_comm, Int.natCast_pow]
  let oddAt (i : Fin (2^r)) : Int := 2 * (i.val : Int) + 1
  let index (s : Int × Int) : Nat := (s.1 / 2).toNat
  let hs := fun (a b : Int) => @survives_iff N a b (r+1) (by omega) hN hw
  refine ⟨fun i => ⟨(oddAt i, partner N (r+1) (oddAt i)), (hs _ _).mpr ?_⟩,
    fun s => ⟨index s.val, ?_⟩, ?_, ?_⟩
  · have hi := i.isLt
    change 0 ≤ 2 * (i.val : Int) + 1 ∧ 2 * (i.val : Int) + 1 < modulus (r+1) ∧
      (2 * (i.val : Int) + 1) % 2 = 1 ∧ _ = _
    exact ⟨by omega, by omega, by omega, rfl⟩
  · obtain ⟨ha, haM, _, _⟩ := (hs _ _).mp s.property
    unfold index
    omega
  · intro i
    apply Fin.ext
    change ((2 * (i.val : Int) + 1) / 2).toNat = i.val
    omega
  · intro s
    obtain ⟨ha, _, hao, hb⟩ := (hs _ _).mp s.property
    apply Subtype.ext
    apply Prod.ext
    · change 2 * (((s.val.1 / 2).toNat : Nat) : Int) + 1 = s.val.1
      omega
    · change partner N (r+1) (2 * (((s.val.1 / 2).toNat : Nat) : Int) + 1) = s.val.2
      rw [show 2 * (((s.val.1 / 2).toNat : Nat) : Int) + 1 = s.val.1 by omega, ← hb]

/-- From the input alone, compute the exponent of the branch count. -/
def branchExponent (n : Nat) : Nat := (n.log2 - 10) / 2

theorem window_at_branchExponent (n : Nat) (hn : 1024 ≤ n) :
    Window (n : Int) (modulus (branchExponent n + 1)) := by
  let r := branchExponent n
  have hn0 : n ≠ 0 := by omega
  have hlog : 10 ≤ n.log2 := (Nat.le_log2 hn0).mpr hn
  have hlow : 10 + r * 2 ≤ n.log2 := by dsimp [r, branchExponent]; omega
  have hhigh : n.log2 < 12 + r * 2 := by dsimp [r, branchExponent]; omega
  have hl : 2 ^ (10 + r * 2) ≤ n := (Nat.le_log2 hn0).mp hlow
  have hu : n < 2 ^ (12 + r * 2) := (Nat.log2_lt hn0).mp hhigh
  have hl' : (2 : Int) ^ (10 + r * 2) ≤ n := Int.ofNat_le.mpr hl
  have hu' : (n : Int) < (2 : Int) ^ (12 + r * 2) := Int.ofNat_lt.mpr hu
  rw [Int.pow_add, Int.pow_mul, show (2 : Int)^10 = 1024 by decide] at hl'
  rw [Int.pow_add, Int.pow_mul, show (2 : Int)^12 = 4096 by decide] at hu'
  change Window (n : Int) ((2 : Int)^(r+1))
  rw [Int.pow_succ]
  obtain ⟨leq, ueq⟩ : 256*((2:Int)^r*2)^2 = 1024*((2:Int)^r)^2 ∧
      1024*((2:Int)^r*2)^2 = 4096*((2:Int)^r)^2 := by constructor <;> grind
  exact ⟨leq ▸ hl', ueq ▸ hu'⟩

/-- For every odd input in range the surviving branches have an explicit
bijection with a finite type whose squared cardinality exceeds n / 4096. -/
theorem input_frontier (n : Nat) (hn : 1024 ≤ n) (hodd : n % 2 = 1) :
    Nonempty (BranchIndex n (modulus (branchExponent n + 1)) (2 ^ branchExponent n)) ∧
    n < 4096 * (2 ^ branchExponent n)^2 := by
  have hw := window_at_branchExponent n hn
  have hodd' : (n : Int) % 2 = 1 := by omega
  refine ⟨⟨survivorsEquiv n _ hodd' hw⟩, ?_⟩
  have h := hw.2
  unfold modulus at h
  rw [Int.pow_succ (2 : Int) (branchExponent n)] at h
  have e (a : Int) : 1024 * (a*2)^2 = 4096*a^2 := by grind
  rw [e] at h
  exact Int.ofNat_lt.mp h

end Research.BalancedBoxFrontier
