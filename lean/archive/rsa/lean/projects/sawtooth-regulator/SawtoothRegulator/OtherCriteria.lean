module

public import SawtoothRegulator.Specifications
public import SawtoothRegulator.Pascal

@[expose] public section
namespace SawtoothRegulator.OtherCriteria

theorem canonical_plateaus {p q t : ℕ} (hp : p.Prime) (hq : q.Prime) (q2 : 2<q)
    (pq : q<p) (cap : t<2*q) :
    (Pascal.signedBinom (p*q) t).val=
      if t<q then 1 else if t<p then p*q+1-p else p*q+1-p-q := by
  rw [Pascal.three_plateaus hp hq q2 pq t cap]
  have size : p+p+p≤p*q := by
    have h := Nat.mul_le_mul_left p (show 3≤q by omega); nlinarith
  by_cases low : t<q
  · simp [low,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (show 1<p*q by omega)]
  · simp only [low,ite_false]
    by_cases middle : t<p
    · simp only [middle,ite_true]
      have cast : ((p*q+1-p:ℕ):ZMod (p*q))=1-(p:ZMod (p*q)) := by
        rw [Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_self,Nat.cast_one,zero_add]
      rw [←cast,ZMod.val_natCast_of_lt (by omega)]
    · simp only [middle,ite_false]
      have cast : ((p*q+1-p-q:ℕ):ZMod (p*q))=1-(p:ZMod (p*q))-q := by
        rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_self,Nat.cast_one,zero_add]
      rw [←cast,ZMod.val_natCast_of_lt (by omega)]

theorem twisted_parity {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : q<p)
    (s : Finset ℕ) (inside : ∀ n∈s, q<n ∧ n<2*q ∧ n%2=1 ∧ m.Coprime n) :
    (s.card:ℤ)-(∑ n∈s, chi (m*(p*q)) n) ≡ (if p∈s then 1 else 0) [ZMOD 2] := by
  have signs (n : ℕ) (_ : n∈s) : chi (m*(p*q)) n=0 ∨ chi (m*(p*q)) n=1 ∨ chi (m*(p*q)) n= -1 := by
    unfold chi; split
    · exact Or.inl rfl
    · rcases jacobiSym.trichotomy (4*(m*(p*q)):ℕ) n with h|h|h <;> first | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr h)
  have zero (n : ℕ) (hn : n∈s) : chi (m*(p*q)) n=0 ↔ n=p := by
    obtain ⟨l,u,o,c⟩ := inside n hn
    rw [odd_symbol_zero o, show 4*(m*(p*q))=(4*(p*q))*m by ring, Nat.coprime_mul_iff_left]
    simpa [c] using (nonunit_only_at_factor hp hq pq l u o)
  have sum : (∑ n∈s,if chi (m*(p*q)) n=0 then (1:ℤ) else 0)=(if p∈s then 1 else 0) := by
    calc _=∑ n∈s,if n=p then (1:ℤ) else 0 := by
           apply Finset.sum_congr rfl; intro n hn; simp only [zero n hn]
         _=_ := by simp
  rw [←sum]
  simpa [Finset.sum_sub_distrib] using weighted_missing s (chi (m*(p*q))) (fun _=>1) signs

def normF (N x y : ℤ) : Prop := x^2-3*y^2= -N
def normB (N x y : ℤ) : Prop := x^2+2*y^2=N
def normH (N x y : ℤ) : Prop := x^2+6*y^2=2*N
noncomputable def splitSupportBound (s : Finset ℕ) (H b signs N : ℝ) : ℝ :=
  (4*signs*H*b^2/(N*(b-1)^2)) * ∏ p∈s, (1+2/Real.sqrt p)
noncomputable def shortWitnessCount (H X : ℝ) := 4*H*(H+1)+8*X*(1+Real.log H)
def smoothingSeriesWeight (χ : ℕ → ℤ) (p a : ℕ) : ℚ := (χ p:ℚ)^a/(p:ℚ)^a
noncomputable def gridResidual (k t A F : ℝ) := (k*(k+1)/2+t*A)/F

theorem fourier_grid_weight (t : ℝ) :
    (1-t)^2=1-2*t+t^2 := by ring

theorem rational_filter {N p z t : ℤ} (factor : p∣N) (root : N∣z^2-t) :
    p∣z^2-t := factor.trans root

end SawtoothRegulator.OtherCriteria

