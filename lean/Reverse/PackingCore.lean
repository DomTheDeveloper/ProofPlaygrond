import Reverse.RouteGeometry
/-!
# Finite disjoint routing certificates

Author: Dom the Developer

The runtime state of each router is one current word.  The finite tables
below assert no uniform bound on synthesis cost or table size.
-/

set_option autoImplicit false

namespace ReverseRoutePacking

open ReverseRoutes

def endpoint (n : Nat) (separated : Bool) (p q : Nat) : Nat :=
  2^n * p + if separated then (if q = 2 then 0 else q-1) else q

def oneBitSteps (width : Nat) : List Nat → Bool
  | a :: b :: rest =>
    decide (distance (bits width a) (bits width b) = 1) &&
      oneBitSteps width (b :: rest)
  | _ => true

/-- A genuine one-bit walk, retaining its full sequence of natural words. -/
inductive Trace (width : Nat) : Nat → Nat → List Nat → Prop
  | nil (x : Nat) : Trace width x x [x]
  | cons {x y z : Nat} {ws : List Nat} :
    Edge (bits width x) (bits width y) →
    Trace width y z ws → Trace width x z (x :: ws)

theorem Trace.nonempty {width x y : Nat} {ws : List Nat}
    (h : Trace width x y ws) : ws ≠ [] := by
  cases h <;> simp

theorem Trace.head_mem {width x y : Nat} {ws : List Nat}
    (h : Trace width x y ws) : x ∈ ws := by
  cases h <;> simp

theorem Trace.last_mem {width x y : Nat} {ws : List Nat}
    (h : Trace width x y ws) : y ∈ ws := by
  induction h with
  | nil => simp
  | cons _ _ ih => simp [ih]

theorem Trace.toPath {width x y : Nat} {ws : List Nat}
    (h : Trace width x y ws) :
    Path (bits width x) (bits width y) (ws.length - 1) := by
  induction h with
  | nil x => exact Path.nil _
  | @cons x y z ws he ht ih =>
    have hn : 0 < ws.length := List.length_pos_iff.mpr ht.nonempty
    have hl : (x :: ws).length - 1 = (ws.length - 1) + 1 := by
      simp only [List.length_cons]
      omega
    rw [hl]
    exact Path.cons he ih

theorem trace_of_checked_steps (width : Nat) (ws : List Nat) (x y : Nat)
    (hh : ws.head? = some x) (hl : ws.getLast? = some y)
    (he : oneBitSteps width ws = true) : Trace width x y ws := by
  induction ws generalizing x with
  | nil => simp at hh
  | cons a ws ih =>
    have hax : a = x := by simpa using hh
    subst a
    cases ws with
    | nil =>
      have hxy : x = y := by simpa using hl
      subst y
      exact Trace.nil x
    | cons b rest =>
      have hs : distance (bits width x) (bits width b) = 1 ∧
          oneBitSteps width (b :: rest) = true := by
        simpa [oneBitSteps] using he
      have hlast : (b :: rest).getLast? = some y := by simpa using hl
      exact Trace.cons (edge_of_distance_one _ _ (by simp) hs.1)
        (ih b (by simp) hlast hs.2)

/-- The last edge of any nontrivial walk, together with its prefix. -/
theorem Trace.last_decomposition {width x y : Nat} {ws : List Nat}
    (h : Trace width x y ws) :
    (x = y ∧ ws = [x]) ∨
      ∃ v k, v ∈ ws ∧ Edge (bits width v) (bits width y) ∧
        Path (bits width x) (bits width v) k ∧ ws.length = k + 2 := by
  induction h with
  | nil x => exact Or.inl ⟨rfl, rfl⟩
  | @cons x y z ws he ht ih =>
    apply Or.inr
    rcases ih with ⟨hyz, hws⟩ | ⟨v, k, hv, he', hp, hlen⟩
    · subst z
      subst ws
      exact ⟨x, 0, by simp, he, Path.nil _, rfl⟩
    · exact ⟨v, k+1, by simp [hv], he', Path.cons he hp, by simp [hlen]⟩

def RouteValid (n : Nat) (sep : Bool) (next : Nat → Nat) (r : SmallRoute) : Prop :=
  TrialPrime r.p ∧ TrialPrime r.q ∧ r.q < r.p ∧ r.p < 2^n ∧
  r.words.head? = some (r.p * r.q) ∧
  r.words.getLast? = some (endpoint n sep r.p r.q) ∧
  (∀ w ∈ r.words, w < 2^(2*n)) ∧ oneBitSteps (2*n) r.words = true ∧
  followsNext next r.words = true

instance (n : Nat) (sep : Bool) (next : Nat → Nat) (r : SmallRoute) :
    Decidable (RouteValid n sep next r) := by
  unfold RouteValid
  infer_instance

theorem valid_trace {n : Nat} {sep : Bool} {next : Nat → Nat} {r : SmallRoute}
    (h : RouteValid n sep next r) :
    Trace (2*n) (r.p*r.q) (endpoint n sep r.p r.q) r.words := by
  obtain ⟨_, _, _, _, hh, hl, _, he, _⟩ := h
  exact trace_of_checked_steps _ _ _ _ hh hl he

def DisjointFamily (rs : List SmallRoute) (paths : SmallRoute → List Nat) : Prop :=
  ∀ r ∈ rs, ∀ s ∈ rs, r ≠ s → ∀ v ∈ paths r, v ∉ paths s

/-- The concatenation certificate entails the ordinary pairwise condition. -/
theorem disjoint_of_flatMap_nodup (rs : List SmallRoute) (paths : SmallRoute → List Nat)
    (hn : (rs.flatMap paths).Nodup) : DisjointFamily rs paths := by
  induction rs with
  | nil => simp [DisjointFamily]
  | cons a rs ih =>
    have hsplit : (paths a).Nodup ∧ (rs.flatMap paths).Nodup ∧
        ∀ v ∈ paths a, ∀ w ∈ rs.flatMap paths, v ≠ w := by
      exact List.nodup_append.mp (show (paths a ++ rs.flatMap paths).Nodup from hn)
    have htail := ih hsplit.2.1
    intro r hr s hs hne v hvr hvs
    simp only [List.mem_cons] at hr hs
    rcases hr with hr | hr <;> rcases hs with hs | hs
    · exact hne (hr.trans hs.symm)
    · subst r
      exact hsplit.2.2 v hvr v (List.mem_flatMap.mpr ⟨s, hs, hvs⟩) rfl
    · subst s
      exact hsplit.2.2 v hvs v (List.mem_flatMap.mpr ⟨r, hr, hvr⟩) rfl
    · exact htail r hr s hs hne v hvr hvs

theorem sum_map_le_sum_map (rs : List SmallRoute) (a b : SmallRoute → Nat)
    (h : ∀ r ∈ rs, a r ≤ b r) : (rs.map a).sum ≤ (rs.map b).sum := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h r (by simp)) (ih (fun s hs => h s (by simp [hs])))

def FamilyWalks (n : Nat) (sep : Bool) (rs : List SmallRoute)
    (paths : SmallRoute → List Nat) : Prop :=
  ∀ r ∈ rs,
    Trace (2*n) (r.p*r.q) (endpoint n sep r.p r.q) (paths r) ∧
    ∀ v ∈ paths r, v < 2^(2*n)

theorem family_hamming_lower_bound {n : Nat} {sep : Bool} {rs : List SmallRoute}
    {paths : SmallRoute → List Nat} (h : FamilyWalks n sep rs paths) :
    (rs.map (fun r => distance (bits (2*n) (r.p*r.q))
      (bits (2*n) (endpoint n sep r.p r.q)))).sum ≤
    (rs.map (fun r => (paths r).length - 1)).sum := by
  apply sum_map_le_sum_map
  intro r hr
  exact (h r hr).1.toPath.distance_le_length

end ReverseRoutePacking
