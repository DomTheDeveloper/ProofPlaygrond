import Research.SquareCollisionGenerator
import Research.SquareCollisionFermat

/-!
# Soundness of a finite prefix of modular center tests

By Dom the Developer.

The residue test modulo 18 assumes the generator class of both primes.
The local square tests and the generic prefix theorem hold independently.
-/

namespace Research.SquareCollisionCount

private theorem reduce_center_residue {n c a : ℕ} (hn : n%4=1)
    (hc : c%72=9*((2*n-1)%8)) (he : c+4*a=4*n+1) : a%18=(n-2)%18 := by
  have h₈ : (2*n-1)%8=1 := by omega
  rw [h₈] at hc
  have hc' := Nat.mod_add_div c 72
  have hform : n-2 = a+18*(c/72) := by omega
  rw [hform, Nat.add_mul_mod_self_left]

/-- The center residue when each of the two odd primes is 2 modulo 3. -/
theorem generator_center_mod_eighteen {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (hpq : p < q) (pm : p%3=2) (qm : q%3=2)
    (hn : (p*q)%4=1) : ((p+q)/2)%18 = (p*q-2)%18 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  have c := count_mod_seventy_two_of_generator hp hq op oq hpq.ne pm qm
  have m := count_plus_twice_sum hp hq op oq hpq.ne
  obtain ⟨i,hi⟩ := op
  obtain ⟨j,hj⟩ := oq
  apply reduce_center_residue hn c
  have ht : 4*((p+q)/2) = 2*(p+q) := by omega
  rw [ht]
  exact m

private theorem proper_center_difference {p q : ℕ} (op : Odd p) (oq : Odd q)
    (hpq : p ≤ q) : ((p+q)/2)^2 = p*q + ((q-p)/2)^2 := by
  obtain ⟨i,hi⟩ := op
  obtain ⟨j,hj⟩ := oq
  have hgap : p + 2*((q-p)/2) = q := by omega
  have hmid : (p+q)/2 = p + (q-p)/2 := by omega
  calc
    _ = (p+(q-p)/2)^2 := by rw [hmid]
    _ = p*(p+2*((q-p)/2))+((q-p)/2)^2 := by ring
    _ = _ := by rw [hgap]

/-- Necessary modular square tests, with a residue witness between 0 and ℓ−1. -/
def localCenterScreens (n a : ℕ) (moduli : List ℕ) : Prop :=
  ∀ ℓ ∈ moduli, ∃ z < ℓ, z^2%ℓ=(a^2-n)%ℓ

/-- The actual midpoint passes every positive-modulus square test, without any
assumptions on prime generation or on the primality of the screening moduli. -/
theorem proper_center_passes_local {p q : ℕ} (op : Odd p) (oq : Odd q) (hpq : p ≤ q)
    (moduli : List ℕ) (hm : ∀ ℓ ∈ moduli, 0 < ℓ) :
    localCenterScreens (p*q) ((p+q)/2) moduli := by
  intro ℓ hℓ
  let b := (q-p)/2
  refine ⟨b%ℓ, Nat.mod_lt _ (hm ℓ hℓ), ?_⟩
  rw [proper_center_difference op oq hpq, Nat.add_sub_cancel_left]
  exact (Nat.pow_mod b 2 ℓ).symm

/-- Every center in the generator class must also pass the local square tests. -/
def generatorCenterScreens (n a : ℕ) (moduli : List ℕ) : Prop :=
  a%18=(n-2)%18 ∧ localCenterScreens n a moduli

theorem generator_center_passes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (hpq : p < q) (pm : p%3=2) (qm : q%3=2)
    (hn : (p*q)%4=1) (moduli : List ℕ) (hm : ∀ ℓ ∈ moduli, 0 < ℓ) :
    generatorCenterScreens (p*q) ((p+q)/2) moduli :=
  ⟨generator_center_mod_eighteen hp hq op oq hpq pm qm hn,
   proper_center_passes_local op oq hpq.le moduli hm⟩

/-- A prefix of failures of a necessary condition bounds both midpoint and gap. -/
theorem excluded_prefix_bounds {p q F : ℕ} (hp : 0 < p) (hq : 0 < q)
    (op : Odd p) (oq : Odd q) (hpq : p ≤ q) (necessary : ℕ → Prop)
    (keep : necessary ((p+q)/2))
    (screen : ∀ i < F, ¬ necessary (firstCenter (p*q)+i)) :
    firstCenter (p*q)+F ≤ (p+q)/2 ∧
      (firstCenter (p*q)+F)^2-p*q ≤ (q-p)^2/4 := by
  have hs := proper_center_difference op oq hpq
  have hn := Nat.mul_pos hp hq
  have hstart : firstCenter (p*q) ≤ (p+q)/2 := by
    have h := @Nat.sqrt_lt' (p*q-1) ((p+q)/2)
    unfold firstCenter
    omega
  have hmid : firstCenter (p*q)+F ≤ (p+q)/2 := by
    by_contra! h
    let i := (p+q)/2 - firstCenter (p*q)
    have hi : i < F := by dsimp [i]; omega
    have he : firstCenter (p*q)+i = (p+q)/2 := by dsimp [i]; omega
    exact screen i hi (he ▸ keep)
  refine ⟨hmid, ?_⟩
  obtain ⟨i,hi⟩ := op
  obtain ⟨j,hj⟩ := oq
  have hgap : q-p = 2*((q-p)/2) := by omega
  have hpow : (q-p)^2=4*((q-p)/2)^2 := calc
    _ = (2*((q-p)/2))^2 := congrArg (fun z : ℕ => z^2) hgap
    _ = _ := by ring
  have hlt := Nat.pow_le_pow_left hmid 2
  omega

theorem excluded_local_prefix_bounds {p q F : ℕ} (hp : 0 < p) (hq : 0 < q)
    (op : Odd p) (oq : Odd q) (hpq : p ≤ q)
    (moduli : List ℕ) (hm : ∀ ℓ ∈ moduli, 0 < ℓ)
    (screen : ∀ i < F, ¬ localCenterScreens (p*q) (firstCenter (p*q)+i) moduli) :
    firstCenter (p*q)+F ≤ (p+q)/2 ∧ (firstCenter (p*q)+F)^2-p*q ≤ (q-p)^2/4 :=
  excluded_prefix_bounds hp hq op oq hpq (fun a => localCenterScreens (p*q) a moduli)
    (proper_center_passes_local op oq hpq moduli hm) screen

theorem excluded_generator_prefix_bounds {p q F : ℕ} (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (hpq : p < q) (pm : p%3=2) (qm : q%3=2)
    (hn : (p*q)%4=1) (moduli : List ℕ) (hm : ∀ ℓ ∈ moduli, 0 < ℓ)
    (screen : ∀ i < F, ¬ generatorCenterScreens (p*q) (firstCenter (p*q)+i) moduli) :
    firstCenter (p*q)+F ≤ (p+q)/2 ∧ (firstCenter (p*q)+F)^2-p*q ≤ (q-p)^2/4 :=
  excluded_prefix_bounds hp.pos hq.pos op oq hpq.le (fun a => generatorCenterScreens (p*q) a moduli)
    (generator_center_passes hp hq op oq hpq pm qm hn moduli hm) screen

end Research.SquareCollisionCount
