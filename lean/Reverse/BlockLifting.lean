import Reverse.TreeStructure
/-!
# Exact block lifting of odd modular partners
Author: Dom the Developer
Every chosen operand block has exactly one partner block.
This is modular compatibility, not a selector of ordinary prime factors.
-/
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
namespace ReverseRoutes.BlockLifting
open ReverseRoutes.Structure

def appendBlock (p : Int) (m : Nat) (u : Int) : Int := p + modulus m * u

theorem modulus_add (m d : Nat) :
    modulus (m+d) = modulus m * modulus d := by
  exact Int.pow_add _ _ _

theorem appendBlock_mod (p : Int) (m : Nat) (u : Int) :
    appendBlock p m u % modulus m = p % modulus m := by
  simp [appendBlock, Int.add_emod, Int.mul_emod_right]

theorem appendBlock_high (p : Int) (m : Nat) (u : Int)
    (hp0 : 0 ≤ p) (hpm : p < modulus m) :
    appendBlock p m u / modulus m = u := by
  rw [appendBlock, Int.add_mul_ediv_left _ _ (Int.ne_of_gt (modulus_pos m)),
    Int.ediv_eq_zero_of_lt hp0 hpm, Int.zero_add]

theorem appendBlock_injective (p : Int) (m : Nat) (u v : Int)
    (h : appendBlock p m u = appendBlock p m v) : u = v := by
  apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (modulus_pos m))
  unfold appendBlock at h
  omega

theorem appendBlock_bounds (p : Int) (m d : Nat) (u : Int)
    (hp0 : 0 ≤ p) (hpm : p < modulus m)
    (hu0 : 0 ≤ u) (hud : u < modulus d) :
    0 ≤ appendBlock p m u ∧ appendBlock p m u < modulus (m+d) := by
  have hm := modulus_pos m
  have hnonneg := Int.mul_nonneg (Int.le_of_lt hm) hu0
  have hmul := Int.mul_le_mul_of_nonneg_left
    (show u+1 ≤ modulus d by omega) (Int.le_of_lt hm)
  have hexpand : modulus m * (u+1) = modulus m * u + modulus m := by grind
  rw [hexpand] at hmul
  rw [modulus_add]
  unfold appendBlock
  constructor <;> omega

theorem appendBlock_odd (p : Int) (m : Nat) (u : Int)
    (hm : 0 < m) (hp : p % 2 = 1) :
    appendBlock p m u % 2 = 1 := by
  have heven : modulus m % 2 = 0 := by
    exact Int.emod_eq_zero_of_dvd (modulus_dvd 1 m hm)
  simp [appendBlock, Int.add_emod, Int.mul_emod, heven, hp]

theorem lifted_partner_prefix (N p : Int) (m d : Nat) (u : Int)
    (hm : 0 < m) (hp : p % 2 = 1) :
    partner N (m+d) (appendBlock p m u) % modulus m = partner N m p := by
  rw [partner_prefix N m (m+d) _ (by omega) (appendBlock_odd p m u hm hp)]
  exact partner_congr N m _ p (appendBlock_odd p m u hm hp) hp
    (appendBlock_mod p m u)

def partnerBlock (N p : Int) (m d : Nat) (u : Int) : Int :=
  partner N (m+d) (appendBlock p m u) / modulus m

theorem partnerBlock_bounds (N p : Int) (m d : Nat) (u : Int) :
    0 ≤ partnerBlock N p m d u ∧ partnerBlock N p m d u < modulus d := by
  have hq := partner_bounds N (m+d) (appendBlock p m u)
  have hm := modulus_pos m
  constructor
  · exact Int.ediv_nonneg hq.1 (Int.le_of_lt hm)
  · apply (Int.ediv_lt_iff_lt_mul hm).mpr
    rw [modulus_add] at hq
    simpa only [Int.mul_comm] using hq.2

theorem partnerBlock_reconstruct (N p : Int) (m d : Nat) (u : Int)
    (hm : 0 < m) (hp : p % 2 = 1) :
    appendBlock (partner N m p) m (partnerBlock N p m d u) =
      partner N (m+d) (appendBlock p m u) := by
  have h := Int.emod_add_mul_ediv
    (partner N (m+d) (appendBlock p m u)) (modulus m)
  rw [lifted_partner_prefix N p m d u hm hp] at h
  exact h

theorem partnerBlock_correct (N p : Int) (m d : Nat) (u : Int)
    (hm : 0 < m) (hp : p % 2 = 1) :
    (appendBlock p m u *
      appendBlock (partner N m p) m (partnerBlock N p m d u)) % modulus (m+d)
      = N % modulus (m+d) := by
  rw [partnerBlock_reconstruct N p m d u hm hp]
  exact partner_correct N (m+d) _ (appendBlock_odd p m u hm hp)

theorem partnerBlock_unique (N p : Int) (m d : Nat) (u v : Int)
    (hm : 0 < m) (hp : p % 2 = 1)
    (hv0 : 0 ≤ v) (hvd : v < modulus d)
    (hcompat : (appendBlock p m u * appendBlock (partner N m p) m v)
      % modulus (m+d) = N % modulus (m+d)) :
    v = partnerBlock N p m d u := by
  have hq := partner_bounds N m p
  have hb := appendBlock_bounds (partner N m p) m d v hq.1 hq.2 hv0 hvd
  have he := (partner_unique N (m+d) (appendBlock p m u)
    (appendBlock (partner N m p) m v) (appendBlock_odd p m u hm hp)).mp hcompat
  rw [Int.emod_eq_of_lt hb.1 hb.2] at he
  rw [← partnerBlock_reconstruct N p m d u hm hp] at he
  exact appendBlock_injective _ m v _ he

def ValidBlock (N p : Int) (m d : Nat) (u v : Int) : Prop :=
  0 ≤ v ∧ v < modulus d ∧
    (appendBlock p m u * appendBlock (partner N m p) m v) % modulus (m+d)
      = N % modulus (m+d)

/-- Every freely selected d-bit operand block has one partner block. -/
theorem every_block_has_unique_partner (N p : Int) (m d : Nat) (u : Int)
    (hm : 0 < m) (hp : p % 2 = 1) :
    ∃ v : Int, ValidBlock N p m d u v ∧
      ∀ w : Int, ValidBlock N p m d u w → w = v := by
  refine ⟨partnerBlock N p m d u, ?_, ?_⟩
  · exact ⟨(partnerBlock_bounds N p m d u).1,
      (partnerBlock_bounds N p m d u).2, partnerBlock_correct N p m d u hm hp⟩
  · intro v hv
    exact partnerBlock_unique N p m d u v hm hp hv.1 hv.2.1 hv.2.2

/-- Precision doubling leaves an entire m-bit operand block free. -/
theorem precision_doubling_unique_partner (N p : Int) (m : Nat) (u : Int)
    (hm : 0 < m) (hp : p % 2 = 1) :
    ∃ v : Int, ValidBlock N p m m u v ∧
      ∀ w : Int, ValidBlock N p m m u w → w = v :=
  every_block_has_unique_partner N p m m u hm hp

/-- All high-block solutions, indexed by the freely chosen first block. -/
def blockFamily (N p : Int) (m d : Nat) : List (Int × Int) :=
  (List.range (2^d)).map fun (u : Nat) => ((u : Int), partnerBlock N p m d (u : Int))

theorem blockFamily_length (N p : Int) (m d : Nat) :
    (blockFamily N p m d).length = 2^d := by
  simp [blockFamily]

theorem blockFamily_nodup (N p : Int) (m d : Nat) :
    (blockFamily N p m d).Nodup := by
  unfold blockFamily
  apply List.Pairwise.map _ _ List.nodup_range
  intro a b hab he
  have h := congrArg Prod.fst he
  have : a = b := by exact Int.ofNat_inj.mp h
  exact hab this

/-- The list is complete: every bounded compatible high-block pair occurs. -/
theorem mem_blockFamily_iff (N p : Int) (m d : Nat) (u v : Int)
    (hm : 0 < m) (hp : p % 2 = 1) :
    (u,v) ∈ blockFamily N p m d ↔
      0 ≤ u ∧ u < modulus d ∧ ValidBlock N p m d u v := by
  constructor
  · intro h
    obtain ⟨a,ha,he⟩ := List.mem_map.mp h
    have hu : (a : Int) = u := congrArg Prod.fst he
    have hv : partnerBlock N p m d (a : Int) = v := congrArg Prod.snd he
    subst u
    subst v
    have haNat := List.mem_range.mp ha
    have haInt := Int.ofNat_lt.mpr haNat
    have haBound : (a : Int) < modulus d := by
      simpa [modulus, Int.natCast_pow] using haInt
    exact ⟨Int.natCast_nonneg a, haBound,
      (partnerBlock_bounds N p m d a).1,
      (partnerBlock_bounds N p m d a).2,
      partnerBlock_correct N p m d a hm hp⟩
  · rintro ⟨hu0,hud,hv⟩
    have hu : (u.toNat : Int) = u := Int.toNat_of_nonneg hu0
    have huNat : u.toNat < 2^d := by
      apply (Int.toNat_lt hu0).mpr
      simpa [modulus, Int.natCast_pow] using hud
    apply List.mem_map.mpr
    refine ⟨u.toNat, List.mem_range.mpr huNat, ?_⟩
    rw [hu]
    have hvEq := partnerBlock_unique N p m d u v hm hp hv.1 hv.2.1 hv.2.2
    exact Prod.ext rfl hvEq.symm

/-- Doubling m bits to 2m bits has exactly 2^m distinct compatible lifts. -/
theorem precision_doubling_exact_family (N p : Int) (m : Nat)
    (hm : 0 < m) (hp : p % 2 = 1) :
    (blockFamily N p m m).length = 2^m ∧
    (blockFamily N p m m).Nodup ∧
    ∀ u v : Int, (u,v) ∈ blockFamily N p m m ↔
      0 ≤ u ∧ u < modulus m ∧ ValidBlock N p m m u v := by
  exact ⟨blockFamily_length N p m m, blockFamily_nodup N p m m,
    fun u v => mem_blockFamily_iff N p m m u v hm hp⟩

end ReverseRoutes.BlockLifting
