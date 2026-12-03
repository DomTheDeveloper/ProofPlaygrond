import RSA.GeneralizedSieve
import RSA.EquationFamilies

/-!
# Sharing necessary tests through exact signatures

An index selects a signature, and a signature selects a Boolean test. Repeated
signatures may be removed from a conjunction without changing its result. The
filtering theorems prove equality of the output lists, including the order and
multiplicity of the original candidates. Only the list of tests is deduplicated.

Preservation of genuine solutions is an explicit hypothesis when constructing a
`CertifiedFilter`. The bound on distinct signatures is a list-length bound, not
a running-time theorem. No cost of constructing signatures, comparing them, or
evaluating their tests is hidden inside a complexity claim.

The weighted specialization shares discriminant tests at the same free integer
coordinate. It makes no identification between the weighted coordinates or
geometric regions attached to different coefficient pairs.
-/

namespace RSA.SharedSignature

open RSA.GeneralizedSieve

universe u v w

variable {ι : Type u} {κ : Type v} {α : Type w}

/-- Conjoin the tests selected by an explicitly supplied list of indices. -/
def allIndices (key : ι → κ) (test : κ → α → Bool)
    (indices : List ι) (x : α) : Bool :=
  indices.all (fun i => test (key i) x)

/-- Conjoin an explicitly supplied list of signature tests. -/
def allKeys (test : κ → α → Bool) (keys : List κ) (x : α) : Bool :=
  keys.all (fun k => test k x)

/-- The signatures actually represented by the selected indices. -/
def distinctKeys [BEq κ] (key : ι → κ) (indices : List ι) : List κ :=
  (indices.map key).eraseDups

theorem same_signature_test (key : ι → κ) (test : κ → α → Bool)
    (i j : ι) (same : key i = key j) (x : α) :
    test (key i) x = test (key j) x := by
  rw [same]

theorem allIndices_eq_allKeys (key : ι → κ) (test : κ → α → Bool)
    (indices : List ι) (x : α) :
    allIndices key test indices x = allKeys test (indices.map key) x := by
  simp [allIndices, allKeys, List.all_map, Function.comp_def]

/-- Mapping indices to keys preserves the exact candidate list. -/
theorem filter_indices_eq_keys (key : ι → κ) (test : κ → α → Bool)
    (indices : List ι) (candidates : List α) :
    candidates.filter (allIndices key test indices) =
      candidates.filter (allKeys test (indices.map key)) := by
  apply List.filter_congr
  intro x _
  exact allIndices_eq_allKeys key test indices x

/-- Conjunction depends on which keys occur, not on their multiplicities. -/
theorem allKeys_same_members (test : κ → α → Bool) (left right : List κ)
    (same : ∀ k, k ∈ left ↔ k ∈ right) (x : α) :
    allKeys test left x = allKeys test right x := by
  apply Bool.eq_iff_iff.mpr
  simp only [allKeys, List.all_eq_true]
  constructor
  · intro h k hk
    exact h k ((same k).mpr hk)
  · intro h k hk
    exact h k ((same k).mp hk)

theorem allKeys_eraseDups [BEq κ] [LawfulBEq κ]
    (test : κ → α → Bool) (keys : List κ) (x : α) :
    allKeys test keys.eraseDups x = allKeys test keys x :=
  allKeys_same_members test keys.eraseDups keys (fun _ => List.mem_eraseDups) x

/-- Removing repeated keys leaves order and multiplicity of candidates intact. -/
theorem filter_keys_eraseDups [BEq κ] [LawfulBEq κ]
    (test : κ → α → Bool) (keys : List κ) (candidates : List α) :
    candidates.filter (allKeys test keys.eraseDups) =
      candidates.filter (allKeys test keys) := by
  apply List.filter_congr
  intro x _
  exact allKeys_eraseDups test keys x

theorem allIndices_eq_distinctKeys [BEq κ] [LawfulBEq κ]
    (key : ι → κ) (test : κ → α → Bool) (indices : List ι) (x : α) :
    allIndices key test indices x = allKeys test (distinctKeys key indices) x := by
  rw [allIndices_eq_allKeys]
  exact (allKeys_eraseDups test (indices.map key) x).symm

/-- Exact output equality; no candidate is merged or reordered. -/
theorem filter_indices_eq_distinctKeys [BEq κ] [LawfulBEq κ]
    (key : ι → κ) (test : κ → α → Bool) (indices : List ι)
    (candidates : List α) :
    candidates.filter (allIndices key test indices) =
      candidates.filter (allKeys test (distinctKeys key indices)) := by
  apply List.filter_congr
  intro x _
  exact allIndices_eq_distinctKeys key test indices x

/-- Removing duplicates selects a sublist, even before equality lawfulness is
used to interpret the surviving keys. -/
theorem eraseDups_sublist [BEq κ] (keys : List κ) :
    keys.eraseDups.Sublist keys := by
  match keys with
  | [] => simp
  | k :: ks =>
    rw [List.eraseDups_cons]
    apply List.Sublist.cons_cons
    exact (eraseDups_sublist (ks.filter (fun j => !j == k))).trans
      List.filter_sublist
termination_by keys.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem eraseDups_nodup [BEq κ] [LawfulBEq κ] (keys : List κ) :
    keys.eraseDups.Nodup := by
  match keys with
  | [] => simp
  | k :: ks =>
    rw [List.eraseDups_cons, List.nodup_cons]
    constructor
    · simp
    · exact eraseDups_nodup (ks.filter (fun j => !j == k))
termination_by keys.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem distinctKeys_nodup [BEq κ] [LawfulBEq κ]
    (key : ι → κ) (indices : List ι) : (distinctKeys key indices).Nodup :=
  eraseDups_nodup (indices.map key)

/-- A cardinality bound on the represented signatures, not a cost model. -/
theorem distinctKeys_length_le [BEq κ] (key : ι → κ) (indices : List ι) :
    (distinctKeys key indices).length ≤ indices.length := by
  have h := (eraseDups_sublist (indices.map key)).length_le
  simpa [distinctKeys] using h

variable {Good : α → Prop}

/-- Certification requires preservation only for the keys actually selected. -/
def selectedFilter (test : κ → α → Bool) (keys : List κ)
    (preserve : ∀ k, k ∈ keys → ∀ x, Good x → test k x = true) :
    CertifiedFilter Good where
  keep := allKeys test keys
  preserves x hg := by
    apply List.all_eq_true.mpr
    intro k hk
    exact preserve k hk x hg

/-- The same supplied preservation proofs certify the distinct selected keys. -/
def sharedFilter [BEq κ] [LawfulBEq κ] (key : ι → κ)
    (test : κ → α → Bool) (indices : List ι)
    (preserve : ∀ k, k ∈ indices.map key → ∀ x, Good x → test k x = true) :
    CertifiedFilter Good :=
  selectedFilter test (distinctKeys key indices) (fun k hk x hg =>
    preserve k (List.mem_eraseDups.mp hk) x hg)

theorem run_selected_eq_shared [BEq κ] [LawfulBEq κ]
    (key : ι → κ) (test : κ → α → Bool) (indices : List ι)
    (preserve : ∀ k, k ∈ indices.map key → ∀ x, Good x → test k x = true)
    (candidates : List α) :
    run (selectedFilter test (indices.map key) preserve) candidates =
      run (sharedFilter key test indices preserve) candidates := by
  exact (filter_keys_eraseDups test (indices.map key) candidates).symm

/-- A globally certified key test can also be used with `allFilters`. -/
def keyFilter (test : κ → α → Bool)
    (preserve : ∀ k x, Good x → test k x = true) (k : κ) :
    CertifiedFilter Good where
  keep := test k
  preserves := preserve k

theorem allFilters_keys_keep (test : κ → α → Bool)
    (preserve : ∀ k x, Good x → test k x = true) (keys : List κ) (x : α) :
    (allFilters (keys.map (keyFilter test preserve))).keep x =
      allKeys test keys x := by
  apply Bool.eq_iff_iff.mpr
  simp [allFilters_accepts, allKeys, keyFilter]

/-- A conjunction of per-index certificates equals the shared conjunction. -/
theorem run_allFilters_eq_shared [BEq κ] [LawfulBEq κ]
    (key : ι → κ) (test : κ → α → Bool) (indices : List ι)
    (preserve : ∀ k x, Good x → test k x = true) (candidates : List α) :
    run (allFilters (indices.map (fun i => keyFilter test preserve (key i))))
        candidates =
      run (allFilters ((distinctKeys key indices).map (keyFilter test preserve)))
        candidates := by
  apply run_congr
  intro x
  rw [show indices.map (fun i => keyFilter test preserve (key i)) =
    (indices.map key).map (keyFilter test preserve) by simp]
  rw [allFilters_keys_keep, allFilters_keys_keep]
  exact (allKeys_eraseDups test (indices.map key) x).symm

/-- The coefficient product is the signature of the free-coordinate family. -/
def productKey (coefficients : Int × Int) : Int :=
  coefficients.1 * coefficients.2

/-- Any Boolean property of the discriminant may be shared through its product
signature. This definition does not assert that the property is necessary. -/
def discriminantTest (N : Int) (check : Int → Bool)
    (multiplier coordinate : Int) : Bool :=
  check (RSA.EquationFamilies.discriminant N multiplier coordinate)

theorem weighted_product_same_test (N a b c d coordinate : Int)
    (check : Int → Bool) (same : a * b = c * d) :
    discriminantTest N check (a * b) coordinate =
      discriminantTest N check (c * d) coordinate := by
  exact congrArg check
    (RSA.EquationFamilies.shared_discriminant N a b c d coordinate same)

/-- This equality shares tests at each supplied free coordinate. The theorem
does not substitute either coefficient pair's weighted-sum map for that input. -/
theorem weighted_filter_eq_shared (N : Int) (check : Int → Bool)
    (coefficients : List (Int × Int)) (coordinates : List Int) :
    coordinates.filter (allIndices productKey (discriminantTest N check) coefficients) =
      coordinates.filter
        (allKeys (discriminantTest N check) (distinctKeys productKey coefficients)) :=
  filter_indices_eq_distinctKeys productKey (discriminantTest N check)
    coefficients coordinates

end RSA.SharedSignature
