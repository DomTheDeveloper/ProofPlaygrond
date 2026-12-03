import CapacityRanks

/-! Type-only interface check of OpenAI/math 3344da59991ed94f9ba711217b29c1d760badfa6.
The caller supplies the upstream statement. No external proof is imported or assumed as an axiom. -/
open scoped Classical Topology
open Filter
namespace SunflowerInterfaceProbe

def UpstreamAtZero : Prop := ∀ (r : ℕ), 3 ≤ r →
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (k : ℕ) (α : Type 0) (F : Finset (Finset α)),
      (∀ A ∈ F, A.card = k) → C ^ k < F.card →
      ∃ G ⊆ F, G.card = r ∧ ∃ K : Finset α,
        ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K

theorem apply_at_zero (published : UpstreamAtZero) (r : ℕ) (hr : 3 ≤ r) :
    Tendsto (SunflowerCapacity.normal r false) atTop (𝓝 (SunflowerCapacity.sigma r)) ∧
    Tendsto (SunflowerCapacity.normal r true) atTop (𝓝 (SunflowerCapacity.sigma r)) :=
  SunflowerCapacity.limits_of_published_statement published hr

end SunflowerInterfaceProbe
#print axioms SunflowerInterfaceProbe.apply_at_zero
