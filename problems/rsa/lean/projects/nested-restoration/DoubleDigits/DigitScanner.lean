module

public import DoubleDigits.Automata
public import DoubleDigits.SumColumns
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace DoubleDigits.Addition
open DoubleDigits.Automata

/-- The finite state consists of the set of still possible boundary carries. -/
def digitScanner (n : ℕ) : Scanner (Column n) (Finset Bool) where
  start := {false}
  step s d := Finset.univ.filter (fun b : Bool => ∃ c ∈ s,
    (d.x.val : ℤ) + d.y.val + c.toNat = d.z.val + (n : ℤ) * b.toNat)
  accept s := decide (false ∈ s)

theorem scanner_carries {n : ℕ} (w : List (Column n)) (s : Finset Bool) :
    (digitScanner n).accept ((digitScanner n).run s w) = true ↔
      ∃ c ∈ s, carries c w := by
  induction w generalizing s with
  | nil => simp [Scanner.run,digitScanner,carries]
  | cons d ds ih =>
    rw [Scanner.run,ih]
    constructor
    · rintro ⟨b,hb,ht⟩
      obtain ⟨c,hc,eq⟩ := (Finset.mem_filter.mp hb).2
      exact ⟨c,hc,b,eq,ht⟩
    · rintro ⟨c,hc,b,eq,ht⟩
      exact ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,c,hc,eq⟩,ht⟩

theorem digit_scanner_correct {n : ℕ} (hn : 2 ≤ n) (w : List (Column n)) :
    (digitScanner n).accept ((digitScanner n).run (digitScanner n).start w) = true ↔
    word Column.x w + word Column.y w = word Column.z w := by
  rw [scanner_carries]
  change (∃ c ∈ ({false} : Finset Bool), carries c w) ↔ _
  simp [full_addition hn]

end DoubleDigits.Addition
