import Std
namespace RSA.PrefixScores
def eitherHit (p q : Bool) : Nat := (p || q).toNat
theorem inclusion_exclusion (p q : Bool) :
    eitherHit p q + (p && q).toNat = p.toNat + q.toNat := by
  cases p <;> cases q <;> decide
theorem score_dominates_designated (p q : Bool) : p.toNat ≤ eitherHit p q := by
  cases p <;> cases q <;> decide
theorem same_sample_gain : 1757 - 1227 = 530 := by decide
theorem separate_sample_order : 1757 * 15523 > 189 * 120000 := by decide
end RSA.PrefixScores
