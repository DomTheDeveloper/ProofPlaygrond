import MultiplierCollision

/-! Public modular gates preserve every weighted first-checkpoint result.
When the multiplier is coprime to a product of two distinct primes, a hit is
equivalent to hitting the designated sum for some allocation of the multiplier. -/
namespace Antiprime.MultiplierGate

open Antiprime.FermatWindow (ceilSqrt)
open Antiprime.WeightedFermat (step step_sound step_recovers classify_split roots_of_square)

/-- Residues of squares, tested by a finite table on a positive modulus. -/
def gate (k d : ℕ) : Bool :=
  (List.range k).any fun r => r^2 % k == d % k

/-- Public first-checkpoint candidate for multiplier m. -/
def center (n m : ℕ) : ℕ := ceilSqrt (4*m*n)

def first (n m : ℕ) : Option ℕ := step n m 1 (center n m)

def sifted (n m : ℕ) (mods : List ℕ) : Option ℕ :=
  if mods.all (fun k => gate k ((center n m)^2-4*m*n)) then first n m else none

theorem gate_of_square {k d y : ℕ} (hk : 0<k) (hs : y^2=d) : gate k d = true := by
  apply List.any_eq_true.mpr
  exact ⟨y%k,List.mem_range.mpr (Nat.mod_lt _ hk),by simp [← hs,← Nat.pow_mod]⟩

theorem step_data {n m x g : ℕ} (hit : step n m 1 x = some g) :
    let y := (x^2-4*m*n).sqrt
    x^2=4*m*n+y^2 ∧ ((x+y)/2).gcd n=g := by
  unfold step at hit
  dsimp only at hit
  simp only [Nat.mul_one] at hit
  split at hit
  next hc =>
    cases hit
    exact ⟨by omega, rfl⟩
  next => contradiction

/-- A rejected residue proves that the full first checkpoint cannot split. -/
theorem reject {n m k : ℕ} (hk : 0<k)
    (bad : gate k ((center n m)^2-4*m*n)=false) : first n m=none := by
  cases h : first n m with
  | none => rfl
  | some g =>
    obtain ⟨hs,_⟩ := step_data h
    have hsq : ((center n m)^2-4*m*n).sqrt^2=(center n m)^2-4*m*n := by omega
    have hg := gate_of_square hk hsq
    simp [bad] at hg

/-- Any list of positive modular gates preserves the returned divisor exactly. -/
theorem sifted_eq (n m : ℕ) {mods : List ℕ} (pos : ∀k∈mods, 0<k) :
    sifted n m mods = first n m := by
  unfold sifted
  split
  · rfl
  next h =>
    cases hfirst : first n m with
    | none => rfl
    | some g =>
      exfalso
      apply h
      apply List.all_eq_true.mpr
      intro k hk
      apply gate_of_square (pos k hk) (y := ((center n m)^2-4*m*n).sqrt)
      obtain ⟨hs,_⟩ := step_data hfirst
      omega

/-- An entire ordered scan returns the same first hit and the same factor. -/
theorem scan_eq (n : ℕ) (menu mods : List ℕ) (pos : ∀ k∈mods, 0<k) :
    menu.findSome? (fun m => sifted n m mods) = menu.findSome? (first n) := by
  have hf : (fun m => sifted n m mods) = first n := funext fun m => sifted_eq n m pos
  rw [hf]

private theorem proper_divisor {p q d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : d ∣ p*q) (h1 : 1<d) (hn : d<p*q) : d=p ∨ d=q := by
  by_cases hpd : p ∣ d
  · obtain ⟨k,rfl⟩ := hpd
    have hk : k ∣ q := Nat.dvd_of_mul_dvd_mul_left hp.pos hd
    rcases (Nat.dvd_prime hq).mp hk with rfl | rfl
    · simp
    · omega
  · have hcop := (hp.coprime_iff_not_dvd.mpr hpd).symm
    exact Or.inr (((Nat.dvd_prime hq).mp (hcop.dvd_of_dvd_mul_left hd)).resolve_left (by omega))

/-- A successful square/gcd at any checkpoint arises from a divisor pair of m. -/
theorem hit_has_allocation {p q m x g : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (hit : step (p*q) m 1 x = some g) :
    ∃ a b, a*b=m ∧ x=a*p+b*q ∧ (g=p ∨ g=q) := by
  let y := (x^2-4*m*(p*q)).sqrt
  let U := (x+y)/2
  let V := (x-y)/2
  have dat : x^2=4*m*(p*q)+y^2 ∧ U.gcd (p*q)=g := step_data hit
  have roots : U+V=x ∧ U*V=m*(p*q) := roots_of_square dat.1
  obtain ⟨hg,hn,hd⟩ := step_sound hit
  rcases proper_divisor hp hq hd hg hn with hegp | hegq
  · have hqp : ¬ q ∣ p := by
      intro h
      exact hne ((Nat.dvd_prime hp).mp h |>.resolve_left hq.ne_one).symm
    obtain ⟨a,b,hm,hu,hv⟩ := classify_split hp.pos hq roots.2 (dat.2.trans hegp) hqp
    exact ⟨a,b,hm,by simpa [hu,hv] using roots.1.symm,Or.inl hegp⟩
  · have hpq : ¬ p ∣ q := by
      intro h
      exact hne ((Nat.dvd_prime hq).mp h |>.resolve_left hp.ne_one)
    have hp' : U*V=m*(q*p) := by simpa [Nat.mul_comm q p] using roots.2
    have hg' : U.gcd (q*p)=q := by simpa [Nat.mul_comm q p] using dat.2.trans hegq
    obtain ⟨b,a,hm,hu,hv⟩ := classify_split hq.pos hp hp' hg' hpq
    exact ⟨a,b,by simpa [Nat.mul_comm a b] using hm,
      by simpa [hu,hv,Nat.add_comm] using roots.1.symm,Or.inr hegq⟩

/-- Complete characterization of coprime first-checkpoint hits, even if the
observed square corresponds to a different allocation than originally intended. -/
theorem first_iff_allocation {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (hc : m.Coprime (p*q)) :
    (first (p*q) m).isSome ↔ ∃ a b, a*b=m ∧ center (p*q) m=a*p+b*q := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨a,b,hm,hx,_⟩ := hit_has_allocation hp hq hne hg
    exact ⟨a,b,hm,hx⟩
  · rintro ⟨a,b,rfl,hx⟩
    have ha := hc.coprime_dvd_left (dvd_mul_right a b)
    have hb := hc.coprime_dvd_left (dvd_mul_left b a)
    have hit := step_recovers hp.one_lt hq.one_lt ha hb
    unfold first
    rw [hx]
    have align : step (p*q) (a*b) 1 (a*p+b*q) = step (p*q) a b (a*p+b*q) := by
      unfold step
      simp [Nat.mul_assoc]
    rw [align,hit]
    rfl

end Antiprime.MultiplierGate
