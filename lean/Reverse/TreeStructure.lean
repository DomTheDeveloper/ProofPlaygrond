import Reverse.Algebra
/-!
# Uniform structure of the reverse-multiplication partner tree
Author: Dom the Developer

The graph here is the graph of modular compatibility.  Its automorphism
structure does not assert a fast selector for exact integer factors.
-/

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

namespace ReverseRoutes.Structure

open ReverseRoutes.Algebra

def modulus (k : Nat) : Int := 2^k

/-- The canonical residue of the explicit geometric modular partner. -/
def partner (N : Int) (k : Nat) (p : Int) : Int :=
  (N * geometric (-2*(p/2)) k) % modulus k

theorem modulus_pos (k : Nat) : 0 < modulus k := Int.pow_pos (by decide)

theorem modulus_dvd (j k : Nat) (hjk : j ≤ k) : modulus j ∣ modulus k := by
  refine ⟨2^(k-j), ?_⟩
  dsimp [modulus]
  rw [← Int.pow_add, Nat.add_sub_of_le hjk]

theorem reduce_modulus (x : Int) (j k : Nat) (hjk : j ≤ k) :
    (x % modulus k) % modulus j = x % modulus j :=
  Int.emod_emod_of_dvd x (modulus_dvd j k hjk)

private theorem odd_form (p : Int) (hp : p % 2 = 1) : p = 1 + 2*(p/2) := by
  omega

theorem partner_correct (N : Int) (k : Nat) (p : Int) (hp : p % 2 = 1) :
    (p * partner N k p) % modulus k = N % modulus k := by
  unfold partner modulus
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  have h := geometric_partner N (p/2) k
  rw [← odd_form p hp] at h
  exact h

theorem partner_unique (N : Int) (k : Nat) (p q : Int) (hp : p % 2 = 1) :
    (p*q) % modulus k = N % modulus k ↔ q % modulus k = partner N k p := by
  rw [odd_form p hp]
  simpa only [modulus, partner, show (1+2*(p/2))/2 = p/2 by omega] using
    geometric_partner_iff N (p/2) q k

theorem partner_bounds (N : Int) (k : Nat) (p : Int) :
    0 ≤ partner N k p ∧ partner N k p < modulus k :=
  ⟨Int.emod_nonneg _ (Int.ne_of_gt (modulus_pos k)),
    Int.emod_lt_of_pos _ (modulus_pos k)⟩

theorem partner_reduced (N : Int) (k : Nat) (p : Int) :
    partner N k p % modulus k = partner N k p := by
  exact Int.emod_emod _ _

theorem partner_odd (N : Int) (k : Nat) (p : Int)
    (hk : 0 < k) (hN : N % 2 = 1) (hp : p % 2 = 1) :
    partner N k p % 2 = 1 := by
  have h := congrArg (fun x => x % 2) (partner_correct N k p hp)
  have hr (x : Int) : x % modulus k % 2 = x % 2 :=
    reduce_modulus x 1 k hk
  rw [hr, hr, Int.mul_emod, hp, Int.one_mul, Int.emod_emod, hN] at h
  exact h

/-- A partner followed by its partner returns the original residue. -/
theorem partner_involution (N : Int) (k : Nat) (p : Int)
    (hk : 0 < k) (hN : N % 2 = 1) (hp : p % 2 = 1) :
    partner N k (partner N k p) = p % modulus k := by
  apply Eq.symm
  apply (partner_unique N k (partner N k p) p (partner_odd N k p hk hN hp)).mp
  simpa only [Int.mul_comm] using partner_correct N k p hp

/-- Reducing a partner to any lower precision gives that lower-precision partner. -/
theorem partner_prefix (N : Int) (j k : Nat) (p : Int)
    (hjk : j ≤ k) (hp : p % 2 = 1) :
    partner N k p % modulus j = partner N j p := by
  apply (partner_unique N j p (partner N k p) hp).mp
  have h := congrArg (fun x => x % modulus j) (partner_correct N k p hp)
  simpa only [reduce_modulus _ j k hjk] using h

theorem partner_congr (N : Int) (k : Nat) (p r : Int)
    (hp : p % 2 = 1) (hr : r % 2 = 1)
    (hpr : p % modulus k = r % modulus k) :
    partner N k p = partner N k r := by
  have h := partner_correct N k p hp
  rw [Int.mul_emod, hpr, ← Int.mul_emod] at h
  simpa only [partner_reduced] using
    (partner_unique N k r (partner N k p) hr).mp h

/-- The odd-unit partner map preserves every common-prefix length exactly. -/
theorem partner_prefix_isometry (N : Int) (j k : Nat) (p r : Int)
    (hjk : j ≤ k) (hN : N % 2 = 1) (hp : p % 2 = 1) (hr : r % 2 = 1) :
    partner N k p % modulus j = partner N k r % modulus j ↔
      p % modulus j = r % modulus j := by
  rw [partner_prefix N j k p hjk hp, partner_prefix N j k r hjk hr]
  constructor
  · intro h
    by_cases hj : 0 < j
    · have he := congrArg (partner N j) h
      simpa only [partner_involution N j p hj hN hp,
        partner_involution N j r hj hN hr] using he
    · have : j = 0 := by omega
      subst j
      simp [modulus]
  · exact partner_congr N j p r hp hr

/-- The first differing bit of an odd input is also the first differing bit
of its modular partner.  This is stronger than mere nonexpansion. -/
theorem partner_first_difference (N : Int) (j k : Nat) (p r : Int)
    (hjk : j+1 ≤ k) (hN : N % 2 = 1) (hp : p % 2 = 1) (hr : r % 2 = 1) :
    (partner N k p % modulus j = partner N k r % modulus j ∧
      partner N k p % modulus (j+1) ≠ partner N k r % modulus (j+1)) ↔
    (p % modulus j = r % modulus j ∧
      p % modulus (j+1) ≠ r % modulus (j+1)) := by
  simp only [ne_eq, partner_prefix_isometry N j k p r (by omega) hN hp hr,
    partner_prefix_isometry N (j+1) k p r hjk hN hp hr]

/-- Multiplication by an odd unit transports the entire partner graph.
Equivalently F_(a²N) = M_a ∘ F_N ∘ M_a⁻¹. -/
theorem partner_scaling_conjugacy (N a p : Int) (k : Nat)
    (ha : a % 2 = 1) (hp : p % 2 = 1) :
    partner (a*a*N) k (a*p) = (a * partner N k p) % modulus k := by
  have hap : (a*p) % 2 = 1 := by rw [Int.mul_emod, ha, hp]; decide
  apply Eq.symm
  apply (partner_unique (a*a*N) k (a*p) (a*partner N k p) hap).mp
  have hpoly : (a*p)*(a*partner N k p) = (a*a)*(p*partner N k p) := by grind
  rw [hpoly, Int.mul_emod, partner_correct N k p hp, ← Int.mul_emod]

theorem partner_fixed_iff_square (N p : Int) (k : Nat) (hp : p % 2 = 1) :
    partner N k p = p % modulus k ↔ (p*p) % modulus k = N % modulus k := by
  exact eq_comm.trans (partner_unique N k p p hp).symm

theorem odd_square_mod_eight (p : Int) (hp : p % 2 = 1) : (p*p) % 8 = 1 := by
  have h : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rw [Int.mul_emod]
  rcases h with h | h | h | h <;> rw [h] <;> decide

/-- No fixed odd residue is possible outside the one-mod-eight class. -/
theorem fixed_point_requires_one_mod_eight (N p : Int) (k : Nat)
    (hk : 3 ≤ k) (hp : p % 2 = 1)
    (hfix : partner N k p = p % modulus k) : N % 8 = 1 := by
  have h := congrArg (fun x => x % modulus 3)
    ((partner_fixed_iff_square N p k hp).mp hfix)
  rw [reduce_modulus _ 3 k hk, reduce_modulus _ 3 k hk] at h
  exact h.symm.trans (odd_square_mod_eight p hp)

/-- Every nonfixed residue has a distinct mate, and the mate returns to it. -/
theorem partner_two_cycle (N p : Int) (k : Nat)
    (hk : 3 ≤ k) (hN : N % 2 = 1) (hp : p % 2 = 1) (hclass : N % 8 ≠ 1) :
    partner N k p ≠ p % modulus k ∧
    partner N k (partner N k p) = p % modulus k := by
  exact ⟨fun h => hclass (fixed_point_requires_one_mod_eight N p k hk hp h),
    partner_involution N k p (by omega) hN hp⟩

private theorem square_lift_criterion (N r m t : Int)
    (hm : 0 < m) (hm4 : m % 4 = 0) (hr : r % 2 = 1)
    (hN : N = r*r + (2*m)*t) (b : Bool) :
    ((r+(b.toNat : Int)*m)*(r+(b.toNat : Int)*m)-N) % (4*m) = 0 ↔
      (b.toNat : Int) = t % 2 := by
  have hm2 : m = 2*(m/2) := by omega
  have hmh : (m/2) % 2 = 0 := by omega
  have hf : (r+(b.toNat : Int)*m)*(r+(b.toNat : Int)*m)-N =
      (2*m)*((b.toNat : Int)*r + (b.toNat : Int)*(b.toNat : Int)*(m/2)-t) := by
    grind
  rw [hf, show 4*m = (2*m)*2 by grind,
    Int.mul_emod_mul_of_pos _ _ (show 0 < 2*m by omega), Int.mul_eq_zero]
  have hmz : 2*m ≠ 0 := by omega
  simp only [hmz, false_or]
  cases b <;> simp only [Bool.toNat_false, Bool.toNat_true, Int.natCast_zero,
    Int.natCast_one, Int.zero_mul, Int.one_mul, Int.zero_add] <;> omega

/-- A square root at precision k can always be corrected at precision k+1
by changing its bit k-1.  This is a root lift, not the two-operand lift. -/
theorem square_root_lift (N r : Int) (k : Nat) (hk : 3 ≤ k)
    (hr : r % 2 = 1) (hroot : (r*r) % modulus k = N % modulus k) :
    ∃ b : Bool,
      let s := r+(b.toNat : Int)*modulus (k-1)
      s % 2 = 1 ∧ (s*s) % modulus (k+1) = N % modulus (k+1) := by
  let m := modulus (k-1)
  have hm : 0 < m := modulus_pos (k-1)
  have hm4 : m % 4 = 0 := by
    have h : modulus 2 ∣ modulus (k-1) := modulus_dvd 2 (k-1) (by omega)
    exact Int.emod_eq_zero_of_dvd h
  have hkm : modulus k = 2*m := by
    have hx : k = (k-1)+1 := by omega
    change (2:Int)^k = 2*2^(k-1)
    conv => lhs; rw [hx, Int.pow_succ]
    exact Int.mul_comm _ _
  have hk1m : modulus (k+1) = 4*m := by
    change (2:Int)^(k+1) = 4*m
    rw [Int.pow_succ]
    change modulus k * 2 = 4*m
    rw [hkm]
    grind
  have hzero : (N-r*r) % (2*m) = 0 := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
    rw [← hkm]
    exact hroot.symm
  let t := (N-r*r)/(2*m)
  have hN : N = r*r + (2*m)*t := by
    have h := Int.mul_ediv_cancel_of_emod_eq_zero hzero
    dsimp [t]
    omega
  have hbit : t % 2 = 0 ∨ t % 2 = 1 := by omega
  have choose : ∃ b : Bool, (b.toNat : Int) = t % 2 := by
    rcases hbit with h | h
    · exact ⟨false, by simp [h]⟩
    · exact ⟨true, by simp [h]⟩
  obtain ⟨b,hb⟩ := choose
  refine ⟨b, ?_, ?_⟩
  · have hm2 : m % 2 = 0 := by omega
    change (r+(b.toNat : Int)*m) % 2 = 1
    rw [Int.add_emod, Int.mul_emod, hm2, hr]
    simp
  · change ((r+(b.toNat : Int)*m)*(r+(b.toNat : Int)*m)) % modulus (k+1) = _
    rw [hk1m]
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      ((square_lift_criterion N r m t hm hm4 hr hN b).mpr hb)

/-- Every integer congruent to one modulo eight has an odd square root at
every finite dyadic precision.  The proof constructs it by successive lifts. -/
theorem one_mod_eight_has_square_root (N : Int) (k : Nat) (hN : N % 8 = 1) :
    ∃ r : Int, r % 2 = 1 ∧ (r*r) % modulus (k+3) = N % modulus (k+3) := by
  induction k with
  | zero =>
      refine ⟨1, rfl, ?_⟩
      simpa [modulus] using hN.symm
  | succ k ih =>
      obtain ⟨r, hr, hroot⟩ := ih
      obtain ⟨b, hb, hs⟩ := square_root_lift N r (k+3) (by omega) hr hroot
      exact ⟨r+(b.toNat : Int)*modulus (k+3-1), hb, hs⟩

/-- Complete all-width existence classification for fixed points. -/
theorem partner_has_fixed_point_iff (N : Int) (k : Nat) (hk : 3 ≤ k) :
    (∃ p : Int, p % 2 = 1 ∧ partner N k p = p % modulus k) ↔ N % 8 = 1 := by
  constructor
  · rintro ⟨p,hp,hfix⟩
    exact fixed_point_requires_one_mod_eight N p k hk hp hfix
  · intro hN
    obtain ⟨p,hp,hroot⟩ := one_mod_eight_has_square_root N (k-3) hN
    have hidx : k-3+3 = k := by omega
    rw [hidx] at hroot
    exact ⟨p,hp,(partner_fixed_iff_square N p k hp).mpr hroot⟩

theorem partner_target_congr (N M p : Int) (k : Nat)
    (hNM : N % modulus k = M % modulus k) : partner N k p = partner M k p := by
  unfold partner
  rw [Int.mul_emod, Int.mul_emod M, hNM]

/-- The multiplication-conjugacy classes of odd partner graphs are exactly
the four odd residue classes modulo eight, at every precision k >= 3. -/
theorem scaling_classes_iff_mod_eight (N M : Int) (k : Nat)
    (hk : 3 ≤ k) (hN : N % 2 = 1) (_hM : M % 2 = 1) :
    (∃ a : Int, a % 2 = 1 ∧ (a*a*N) % modulus k = M % modulus k) ↔
      N % 8 = M % 8 := by
  constructor
  · rintro ⟨a,ha,heq⟩
    have h := congrArg (fun x => x % modulus 3) heq
    rw [reduce_modulus _ 3 k hk, reduce_modulus _ 3 k hk] at h
    change (a*a*N) % 8 = M % 8 at h
    rw [Int.mul_emod, odd_square_mod_eight a ha, Int.one_mul,
      Int.emod_emod] at h
    exact h
  · intro hclass
    let U := partner M k N
    have hU3 : U % 8 = 1 := by
      change partner M k N % modulus 3 = 1
      rw [partner_prefix M 3 k N hk hN]
      have h := (partner_unique M 3 N 1 hN).mp (by
        simpa [modulus] using hclass)
      simpa [modulus] using h.symm
    obtain ⟨a,ha,hroot⟩ := one_mod_eight_has_square_root U (k-3) hU3
    have hidx : k-3+3 = k := by omega
    rw [hidx] at hroot
    refine ⟨a,ha,?_⟩
    calc
      (a*a*N) % modulus k = (U*N) % modulus k := by
        rw [Int.mul_emod, Int.mul_emod U, hroot]
      _ = M % modulus k := by
        simpa only [U, Int.mul_comm] using partner_correct M k N hN

/-- Same-class targets share one complete partner-graph template after an
explicit odd multiplicative change of vertex labels. -/
theorem same_class_partner_graph_conjugacy (N M : Int) (k : Nat)
    (hk : 3 ≤ k) (hN : N % 2 = 1) (hM : M % 2 = 1)
    (hclass : N % 8 = M % 8) :
    ∃ a : Int, a % 2 = 1 ∧ ∀ p : Int, p % 2 = 1 →
      partner M k (a*p) = (a*partner N k p) % modulus k := by
  obtain ⟨a,ha,hscale⟩ := (scaling_classes_iff_mod_eight N M k hk hN hM).mpr hclass
  refine ⟨a,ha,?_⟩
  intro p hp
  rw [← partner_target_congr (a*a*N) M (a*p) k hscale]
  exact partner_scaling_conjugacy N a p k ha hp

theorem odd_mul_zero_iff (a x : Int) (k : Nat) (ha : a % 2 = 1) :
    (a*x) % modulus k = 0 ↔ x % modulus k = 0 := by
  simpa [partner] using partner_unique 0 k a x ha

private theorem square_one_half_modulus (p : Int) (k : Nat)
    (hk : 3 ≤ k) (hp : p % 2 = 1) (hsq : (p*p) % modulus k = 1) :
    (p-1) % modulus (k-1) = 0 ∨ (p+1) % modulus (k-1) = 0 := by
  have hkm : modulus k = 2*modulus (k-1) := by
    have hx : k = (k-1)+1 := by omega
    change (2:Int)^k = 2*2^(k-1)
    conv => lhs; rw [hx, Int.pow_succ]
    exact Int.mul_comm _ _
  have hzero : (p*p-1) % modulus k = 0 := by
    rw [Int.sub_emod, hsq]
    have hpos : 1 < modulus k := by
      have hpow : modulus k = 8*modulus (k-3) := by
        dsimp [modulus]
        have hx : k = 3+(k-3) := by omega
        conv => lhs; rw [hx, Int.pow_add]
        rfl
      have := modulus_pos (k-3)
      rw [hpow]
      omega
    rw [Int.emod_eq_of_lt (by omega) hpos]
    simp
  have hcases : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hcases with hc | hc
  · left
    let u := (p+1)/2
    have hu : u % 2 = 1 := by dsimp [u]; omega
    have hpu : p+1 = 2*u := by dsimp [u]; omega
    have hf : p*p-1 = 2*(u*(p-1)) := by grind
    rw [hf, hkm, Int.mul_emod_mul_of_pos _ _ (by decide)] at hzero
    have hz : (u*(p-1)) % modulus (k-1) = 0 := by omega
    exact (odd_mul_zero_iff u (p-1) (k-1) hu).mp hz
  · right
    let u := (p-1)/2
    have hu : u % 2 = 1 := by dsimp [u]; omega
    have hpu : p-1 = 2*u := by dsimp [u]; omega
    have hf : p*p-1 = 2*(u*(p+1)) := by grind
    rw [hf, hkm, Int.mul_emod_mul_of_pos _ _ (by decide)] at hzero
    have hz : (u*(p+1)) % modulus (k-1) = 0 := by omega
    exact (odd_mul_zero_iff u (p+1) (k-1) hu).mp hz

private theorem two_lifts_of_zero (x m : Int) (hm : 0 < m) (hx : x % m = 0) :
    x % (2*m) = 0 ∨ x % (2*m) = m := by
  have hrepr : x = m*(x/m) := (Int.mul_ediv_cancel_of_emod_eq_zero hx).symm
  have heq : x % (2*m) = m*((x/m)%2) := by
    calc
      x % (2*m) = (m*(x/m)) % (m*2) := by rw [← hrepr, Int.mul_comm m 2]
      _ = m*((x/m)%2) := Int.mul_emod_mul_of_pos _ _ hm
  have hcases : (x/m)%2 = 0 ∨ (x/m)%2 = 1 := by omega
  rcases hcases with h | h
  · left; rw [heq,h]; simp
  · right; rw [heq,h]; simp

/-- The only odd square roots of one modulo 2^k are the four classical
residues.  This exact list is uniform over every k >= 3. -/
theorem square_one_four_residues (p : Int) (k : Nat)
    (hk : 3 ≤ k) (hp : p % 2 = 1) (hsq : (p*p) % modulus k = 1) :
    p % modulus k = 1 ∨ p % modulus k = modulus (k-1)+1 ∨
      p % modulus k = modulus k-1 ∨ p % modulus k = modulus (k-1)-1 := by
  have hkm : modulus k = 2*modulus (k-1) := by
    have hx : k = (k-1)+1 := by omega
    change (2:Int)^k = 2*2^(k-1)
    conv => lhs; rw [hx, Int.pow_succ]
    exact Int.mul_comm _ _
  have hm4 : 4 ≤ modulus (k-1) := by
    have hpow : modulus (k-1) = 4*modulus (k-3) := by
      dsimp [modulus]
      have hx : k-1 = 2+(k-3) := by omega
      conv => lhs; rw [hx, Int.pow_add]
      rfl
    have := modulus_pos (k-3)
    rw [hpow]
    omega
  rcases square_one_half_modulus p k hk hp hsq with h | h
  · have hl := two_lifts_of_zero (p-1) (modulus (k-1)) (modulus_pos _) h
    rw [← hkm] at hl
    rcases hl with hl | hl
    · left
      have he := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hl
      have ho : 1 % modulus k = 1 := Int.emod_eq_of_lt (by omega) (by omega)
      exact he.trans ho
    · right; left
      have he : (p-1) % modulus k = (modulus (k-1)) % modulus k := by
        rw [hl, Int.emod_eq_of_lt (by omega) (by omega)]
      have hz := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he
      have hf : p-1-modulus (k-1) = p-(modulus (k-1)+1) := by omega
      rw [hf] at hz
      have he' := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hz
      exact he'.trans (Int.emod_eq_of_lt (by omega) (by omega))
  · have hl := two_lifts_of_zero (p+1) (modulus (k-1)) (modulus_pos _) h
    rw [← hkm] at hl
    rcases hl with hl | hl
    · right; right; left
      have hz : (p-(modulus k-1)) % modulus k = 0 := by
        have hf : p-(modulus k-1) = p+1-modulus k := by omega
        rw [hf, Int.sub_emod_right, hl]
      have he := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hz
      exact he.trans (Int.emod_eq_of_lt (by omega) (by omega))
    · right; right; right
      have he : (p+1) % modulus k = (modulus (k-1)) % modulus k := by
        rw [hl, Int.emod_eq_of_lt (by omega) (by omega)]
      have hz := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he
      have hf : p+1-modulus (k-1) = p-(modulus (k-1)-1) := by omega
      rw [hf] at hz
      have he' := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hz
      exact he'.trans (Int.emod_eq_of_lt (by omega) (by omega))

private theorem square_half_turn (p m : Int) (hm : m % 2 = 0) :
    ((p+m)*(p+m)) % (2*m) = (p*p) % (2*m) := by
  have hm2 : m = 2*(m/2) := by omega
  have hf : (p+m)*(p+m) = p*p+(2*m)*(p+m/2) := by grind
  rw [hf, Int.add_mul_emod_self_left]

private theorem square_mod_congr (p q m : Int) (h : p % m = q % m) :
    (p*p) % m = (q*q) % m := by
  rw [Int.mul_emod, Int.mul_emod q q, h]

private theorem modulus_half_data (k : Nat) (hk : 3 ≤ k) :
    modulus k = 2*modulus (k-1) ∧ 4 ≤ modulus (k-1) ∧ modulus (k-1) % 2 = 0 := by
  have hkm : modulus k = 2*modulus (k-1) := by
    have hx : k = (k-1)+1 := by omega
    change (2:Int)^k = 2*2^(k-1)
    conv => lhs; rw [hx, Int.pow_succ]
    exact Int.mul_comm _ _
  have hm4 : 4 ≤ modulus (k-1) := by
    have hpow : modulus (k-1) = 4*modulus (k-3) := by
      dsimp [modulus]
      have hx : k-1 = 2+(k-3) := by omega
      conv => lhs; rw [hx, Int.pow_add]
      rfl
    have := modulus_pos (k-3)
    rw [hpow]
    omega
  refine ⟨hkm,hm4,?_⟩
  exact Int.emod_eq_zero_of_dvd (modulus_dvd 1 (k-1) (by omega))

def rootsOfOne (k : Nat) : List Int :=
  [1, modulus (k-1)+1, modulus k-1, modulus (k-1)-1]

theorem rootsOfOne_length (k : Nat) : (rootsOfOne k).length = 4 := rfl

theorem rootsOfOne_nodup (k : Nat) (hk : 3 ≤ k) : (rootsOfOne k).Nodup := by
  obtain ⟨hkm,hm4,_⟩ := modulus_half_data k hk
  simp only [rootsOfOne, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    List.nodup_nil, not_false_eq_true, and_true, not_or]
  omega

theorem mem_rootsOfOne_iff (p : Int) (k : Nat) (hk : 3 ≤ k)
    (hp0 : 0 ≤ p) (hpb : p < modulus k) (hp : p % 2 = 1) :
    p ∈ rootsOfOne k ↔ (p*p) % modulus k = 1 := by
  obtain ⟨hkm,hm4,hme⟩ := modulus_half_data k hk
  have hred : p % modulus k = p := Int.emod_eq_of_lt hp0 hpb
  constructor
  · intro h
    simp only [rootsOfOne, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h
    · subst p
      exact Int.emod_eq_of_lt (by decide) (by omega)
    · subst p
      have hs := square_half_turn 1 (modulus (k-1)) hme
      rw [← hkm] at hs
      have he : 1+modulus (k-1) = modulus (k-1)+1 := by omega
      rw [he] at hs
      exact hs.trans (Int.emod_eq_of_lt (by decide) (by omega))
    · subst p
      have he : (modulus k-1) % modulus k = (-1) % modulus k := by
        simpa only [Int.mul_one] using Int.mul_sub_emod_self_left (modulus k) 1 1
      have hs := square_mod_congr (modulus k-1) (-1) (modulus k) he
      exact hs.trans (Int.emod_eq_of_lt (by decide) (by omega))
    · subst p
      have hs := square_half_turn (-1) (modulus (k-1)) hme
      rw [← hkm] at hs
      have he : -1+modulus (k-1) = modulus (k-1)-1 := by omega
      rw [he] at hs
      exact hs.trans (Int.emod_eq_of_lt (by decide) (by omega))
  · intro h
    have hfour := square_one_four_residues p k hk hp h
    rw [hred] at hfour
    simpa only [rootsOfOne, List.mem_cons, List.not_mem_nil, or_false] using hfour

theorem odd_mul_mod_cancel (a p q : Int) (k : Nat) (ha : a % 2 = 1) :
    (a*p) % modulus k = (a*q) % modulus k ↔ p % modulus k = q % modulus k := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  have hf : a*p-a*q = a*(p-q) := by grind
  rw [hf, odd_mul_zero_iff a (p-q) k ha]
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.symm

theorem rootsOfOne_valid (p : Int) (k : Nat) (hk : 3 ≤ k) (h : p ∈ rootsOfOne k) :
    0 ≤ p ∧ p < modulus k ∧ p % 2 = 1 := by
  obtain ⟨hkm,hm4,hme⟩ := modulus_half_data k hk
  simp only [rootsOfOne, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h <;> subst p <;> constructor
  all_goals omega

def scaledRoots (a : Int) (k : Nat) : List Int :=
  (rootsOfOne k).map (fun p => (a*p) % modulus k)

theorem scaledRoots_length (a : Int) (k : Nat) : (scaledRoots a k).length = 4 := by
  simp only [scaledRoots, List.length_map, rootsOfOne_length]

theorem scaledRoots_nodup (a : Int) (k : Nat) (hk : 3 ≤ k) (ha : a % 2 = 1) :
    (scaledRoots a k).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem ?_ (rootsOfOne_nodup k hk)
  intro p q hp hq hpq heq
  have hbP := rootsOfOne_valid p k hk hp
  have hbQ := rootsOfOne_valid q k hk hq
  have hc := (odd_mul_mod_cancel a p q k ha).mp heq
  rw [Int.emod_eq_of_lt hbP.1 hbP.2.1, Int.emod_eq_of_lt hbQ.1 hbQ.2.1] at hc
  exact hpq hc

theorem scaledRoots_valid (a p : Int) (k : Nat) (hk : 3 ≤ k) (ha : a % 2 = 1)
    (h : p ∈ scaledRoots a k) : 0 ≤ p ∧ p < modulus k ∧ p % 2 = 1 := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  have hv := rootsOfOne_valid r k hk hr
  refine ⟨Int.emod_nonneg _ (Int.ne_of_gt (modulus_pos k)),
    Int.emod_lt_of_pos _ (modulus_pos k),?_⟩
  have he := reduce_modulus (a*r) 1 k (by omega)
  change (a*r) % modulus k % 2 = (a*r) % 2 at he
  rw [he,Int.mul_emod,ha,hv.2.2]
  decide

/-- Multiplying the four roots of one by any odd a gives exactly the four
canonical square roots of a². -/
theorem mem_scaledRoots_iff (a p : Int) (k : Nat) (hk : 3 ≤ k)
    (ha : a % 2 = 1) (hp0 : 0 ≤ p) (hpb : p < modulus k) (hp : p % 2 = 1) :
    p ∈ scaledRoots a k ↔ (p*p) % modulus k = (a*a) % modulus k := by
  constructor
  · intro h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    have hv := rootsOfOne_valid r k hk hr
    have hs := (mem_rootsOfOne_iff r k hk hv.1 hv.2.1 hv.2.2).mp hr
    have hf : (a*r)*(a*r) = (a*a)*(r*r) := by grind
    calc
      (((a*r)%modulus k)*((a*r)%modulus k)) % modulus k =
          ((a*r)*(a*r)) % modulus k := (Int.mul_emod _ _ _).symm
      _ = ((a*a)*(r*r)) % modulus k := by rw [hf]
      _ = (a*a) % modulus k := by
        rw [Int.mul_emod,hs,Int.mul_one,Int.emod_emod]
  · intro hs
    let r := partner p k a
    have hr := partner_bounds p k a
    have hro : r % 2 = 1 := partner_odd p k a (by omega) hp ha
    have har : (a*r) % modulus k = p % modulus k := partner_correct p k a ha
    have hf : (a*r)*(a*r) = (a*a)*(r*r) := by grind
    have hprod : ((a*a)*(r*r)) % modulus k = ((a*a)*1) % modulus k := by
      calc
        ((a*a)*(r*r)) % modulus k = ((a*r)*(a*r)) % modulus k := by rw [hf]
        _ = (p*p) % modulus k := square_mod_congr _ _ _ har
        _ = ((a*a)*1) % modulus k := by simpa only [Int.mul_one] using hs
    have haa : (a*a) % 2 = 1 := by rw [Int.mul_emod,ha]; decide
    have hsq := (odd_mul_mod_cancel (a*a) (r*r) 1 k haa).mp hprod
    have hm := modulus_half_data k hk
    rw [Int.emod_eq_of_lt (by decide) (show 1 < modulus k by omega)] at hsq
    have hmem := (mem_rootsOfOne_iff r k hk hr.1 hr.2 hro).mpr hsq
    apply List.mem_map.mpr
    refine ⟨r,hmem,?_⟩
    exact har.trans (Int.emod_eq_of_lt hp0 hpb)

def fixedResidue (N : Int) (k : Nat) (p : Int) : Prop :=
  0 ≤ p ∧ p < modulus k ∧ p % 2 = 1 ∧ partner N k p = p

/-- The exact fixed-point count is four in the one-mod-eight class.  The
witness is a duplicate-free four-entry list, with complete membership proof. -/
theorem exactly_four_fixed_residues (N : Int) (k : Nat) (hk : 3 ≤ k)
    (hN : N % 8 = 1) :
    ∃ xs : List Int, xs.length = 4 ∧ xs.Nodup ∧
      ∀ p : Int, p ∈ xs ↔ fixedResidue N k p := by
  obtain ⟨a,ha,hroot⟩ := one_mod_eight_has_square_root N (k-3) hN
  have hidx : k-3+3 = k := by omega
  rw [hidx] at hroot
  refine ⟨scaledRoots a k,scaledRoots_length a k,scaledRoots_nodup a k hk ha,?_⟩
  intro p
  constructor
  · intro h
    have hp := scaledRoots_valid a p k hk ha h
    have hs := (mem_scaledRoots_iff a p k hk ha hp.1 hp.2.1 hp.2.2).mp h
    refine ⟨hp.1,hp.2.1,hp.2.2,?_⟩
    have hf := (partner_fixed_iff_square N p k hp.2.2).mpr (hs.trans hroot)
    exact hf.trans (Int.emod_eq_of_lt hp.1 hp.2.1)
  · rintro ⟨hp0,hpb,hpo,hfix⟩
    have hf : partner N k p = p % modulus k := by
      rw [hfix,Int.emod_eq_of_lt hp0 hpb]
    have hs := (partner_fixed_iff_square N p k hpo).mp hf
    exact (mem_scaledRoots_iff a p k hk ha hp0 hpb hpo).mpr (hs.trans hroot.symm)

theorem partner_at_one (N : Int) (k : Nat) : partner N k 1 = N % modulus k := by
  exact ((partner_unique N k 1 N rfl).mp (by simp)).symm

/-- The target label itself belongs to the trivial 1-N orbit.  Iterating the
modular partner map from N therefore does not visit a nontrivial factor pair. -/
theorem partner_at_target (N : Int) (k : Nat) (hk : 0 < k) (hN : N % 2 = 1) :
    partner N k N = 1 := by
  have h := (partner_unique N k N 1 hN).mp (by simp)
  have hm : 1 < modulus k := by
    have he : modulus k = 2*modulus (k-1) := by
      have hx : k = (k-1)+1 := by omega
      change (2:Int)^k = 2*2^(k-1)
      conv => lhs; rw [hx,Int.pow_succ]
      exact Int.mul_comm _ _
    have := modulus_pos (k-1)
    rw [he]
    omega
  exact h.symm.trans (Int.emod_eq_of_lt (by decide) hm)

theorem root_orbit_is_trivial (N : Int) (k : Nat) (hk : 0 < k) (hN : N % 2 = 1) :
    partner N k N = 1 ∧ partner N k 1 = N % modulus k :=
  ⟨partner_at_target N k hk hN, partner_at_one N k⟩

/-- The scaling equation is necessary as well as sufficient for the stated
graph transport.  This pins down the meaning of multiplication-conjugacy. -/
theorem multiplicative_transport_iff (N M a : Int) (k : Nat) (ha : a % 2 = 1) :
    (∀ p : Int, p % 2 = 1 →
      partner M k (a*p) = (a*partner N k p) % modulus k) ↔
      (a*a*N) % modulus k = M % modulus k := by
  constructor
  · intro h
    have h1 := h 1 rfl
    rw [Int.mul_one,partner_at_one] at h1
    rw [Int.mul_emod a (N % modulus k),Int.emod_emod,← Int.mul_emod] at h1
    have hc := partner_correct M k a ha
    rw [h1,Int.mul_emod,Int.emod_emod,← Int.mul_emod] at hc
    simpa only [Int.mul_assoc] using hc
  · intro hscale p hp
    rw [← partner_target_congr (a*a*N) M (a*p) k hscale]
    exact partner_scaling_conjugacy N a p k ha hp

theorem multiplicative_conjugacy_classes (N M : Int) (k : Nat)
    (hk : 3 ≤ k) (hN : N % 2 = 1) (hM : M % 2 = 1) :
    (∃ a : Int, a % 2 = 1 ∧ ∀ p : Int, p % 2 = 1 →
      partner M k (a*p) = (a*partner N k p) % modulus k) ↔
      N % 8 = M % 8 := by
  constructor
  · rintro ⟨a,ha,htransport⟩
    exact (scaling_classes_iff_mod_eight N M k hk hN hM).mp
      ⟨a,ha,(multiplicative_transport_iff N M a k ha).mp htransport⟩
  · exact same_class_partner_graph_conjugacy N M k hk hN hM

/-- A bounded example showing why conjugacy does not preserve exact ordinary
factor products: the transported 1--7 pair becomes 11--13 modulo 64. -/
theorem toy_conjugacy_does_not_select_factors :
    (11*11*7 : Int) % modulus 6 = 15 ∧
    partner 7 6 1 = 7 ∧ partner 15 6 11 = 13 ∧ partner 15 6 13 = 11 ∧
    (11*13 : Int) = 143 ∧ partner 15 6 5 = 3 ∧ (5*3 : Int) = 15 := by
  decide

end ReverseRoutes.Structure
