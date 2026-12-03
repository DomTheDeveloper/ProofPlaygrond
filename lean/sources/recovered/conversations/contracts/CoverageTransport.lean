import Std

/-!
# Coverage under a change of representation

This is generic mathematics about keys, a supplied decoder, and a predicate
constant on each key fiber. It contains no factor search or number-theoretic
specialization. The decoder is an explicit function; its totality and domain
properties are hypotheses to prove, not an assumed efficient witness oracle.

The concrete example consists of records `(key, payload)` with a predicate that
depends only on the key. One representative per key preserves existence of a
valid record. This does not justify discarding coordinates for a predicate that
depends on them. Construction and decoder running times are not inferred from
output-list length; they require their own cost proofs.
-/

namespace CoverageTransport

def decoded (decode : β → Option α) (keys : List β) : List α :=
  keys.filterMap decode

/-- Every represented key has a decoded point in its intended domain and fiber. -/
structure FiberCertificate (domain : α → Prop) (key : α → β)
    (decode : β → Option α) (keys : List β) : Prop where
  keysCover : ∀ x, domain x → key x ∈ keys
  decoderTotal : ∀ k ∈ keys, ∃ x, decode k = some x
  decoderDomain : ∀ k ∈ keys, ∀ x, decode k = some x → domain x
  decoderKey : ∀ k ∈ keys, ∀ x, decode k = some x → key x = k

def FiberInvariant (domain : α → Prop) (key : α → β) (good : α → Prop) : Prop :=
  ∀ x y, domain x → domain y → key x = key y → (good x ↔ good y)

/-- Validity transfers to a decoded representative only with fiber invariance. -/
theorem representative_lift (domain : α → Prop) (key : α → β)
    (decode : β → Option α) (keys : List β) (good : α → Prop)
    (certificate : FiberCertificate domain key decode keys)
    (invariant : FiberInvariant domain key good)
    (x : α) (inDomain : domain x) (valid : good x) :
    ∃ y ∈ decoded decode keys, domain y ∧ good y ∧ key y = key x := by
  have represented := certificate.keysCover x inDomain
  obtain ⟨y, decodedY⟩ := certificate.decoderTotal (key x) represented
  have domainY := certificate.decoderDomain (key x) represented y decodedY
  have sameKey := certificate.decoderKey (key x) represented y decodedY
  refine ⟨y, List.mem_filterMap.mpr ⟨key x, represented, decodedY⟩,
    domainY, ?_, sameKey⟩
  exact (invariant x y inDomain domainY sameKey.symm).mp valid

/-- The implicit source domain and decoded representatives have the same coverage. -/
theorem coverage_iff (domain : α → Prop) (key : α → β)
    (decode : β → Option α) (keys : List β) (good : α → Prop)
    (certificate : FiberCertificate domain key decode keys)
    (invariant : FiberInvariant domain key good) :
    (∃ x, domain x ∧ good x) ↔ ∃ y ∈ decoded decode keys, good y := by
  constructor
  · rintro ⟨x, hx, goodX⟩
    obtain ⟨y, member, _, goodY, _⟩ :=
      representative_lift domain key decode keys good certificate invariant x hx goodX
    exact ⟨y, member, goodY⟩
  · rintro ⟨y, member, goodY⟩
    obtain ⟨k, represented, decodedY⟩ := List.mem_filterMap.mp member
    exact ⟨y, certificate.decoderDomain k represented y decodedY, goodY⟩

/-- A size bound on decoded output, not on the computation inside the decoder. -/
theorem decoded_length_le (decode : β → Option α) (keys : List β) :
    (decoded decode keys).length ≤ keys.length := by
  exact List.length_filterMap_le decode keys

def RowDomain (width copies : Nat) (record : Nat × Nat) : Prop :=
  record.1 < width ∧ record.2 < copies

def representatives (width : Nat) : List (Nat × Nat) :=
  decoded (fun k => some (k, 0)) (List.range width)

/-- An uncompressed domain used only for a mathematical size comparison. -/
def recordGrid (width copies : Nat) : List (Nat × Nat) :=
  (List.range width).flatMap fun k =>
    (List.range copies).map fun payload => (k, payload)

/-- The concrete decoder `(k, 0)` is valid whenever each fiber is nonempty. -/
theorem coordinate_certificate (width copies : Nat) (nonempty : 0 < copies) :
    FiberCertificate (RowDomain width copies) Prod.fst
      (fun k => some (k, 0)) (List.range width) := by
  constructor
  · intro x hx
    exact List.mem_range.mpr hx.1
  · intro k _
    exact ⟨(k, 0), rfl⟩
  · intro k member x decodedX
    have equal : (k, 0) = x := Option.some.inj decodedX
    subst x
    exact ⟨List.mem_range.mp member, nonempty⟩
  · intro k _ x decodedX
    have equal : (k, 0) = x := Option.some.inj decodedX
    subst x
    rfl

/-- Every predicate on the first coordinate is covered by the smaller representation. -/
theorem coordinate_coverage (width copies : Nat) (nonempty : 0 < copies)
    (predicate : Nat → Prop) :
    (∃ x, RowDomain width copies x ∧ predicate x.1) ↔
      ∃ y ∈ representatives width, predicate y.1 := by
  apply coverage_iff (RowDomain width copies) Prod.fst
    (fun k => some (k, 0)) (List.range width) (fun x => predicate x.1)
    (coordinate_certificate width copies nonempty)
  intro x y _ _ equal
  change x.1 = y.1 at equal
  change predicate x.1 ↔ predicate y.1
  rw [equal]

/-- The explicit grid really represents the stated domain. -/
theorem recordGrid_membership (width copies : Nat) (record : Nat × Nat) :
    record ∈ recordGrid width copies ↔ RowDomain width copies record := by
  rcases record with ⟨k, payload⟩
  simp [recordGrid, RowDomain]

/-- Exact output sizes: one representative per key instead of all payload copies. -/
theorem coordinate_sizes (width copies : Nat) :
    (representatives width).length = width ∧
      (recordGrid width copies).length = width * copies := by
  constructor
  · simp [representatives, decoded]
  · simp only [recordGrid, List.length_flatMap, List.length_map, List.length_range]
    have constantMap : (List.range width).map (fun _ => copies) =
        List.replicate width copies := by
      simpa using (List.map_const' (b := copies) (l := List.range width))
    rw [constantMap]
    simp

end CoverageTransport

#print axioms CoverageTransport.representative_lift
#print axioms CoverageTransport.coverage_iff
#print axioms CoverageTransport.decoded_length_le
#print axioms CoverageTransport.coordinate_certificate
#print axioms CoverageTransport.coordinate_coverage
#print axioms CoverageTransport.recordGrid_membership
#print axioms CoverageTransport.coordinate_sizes
