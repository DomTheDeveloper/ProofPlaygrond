module

public import SawtoothRegulator.Search

@[expose] public section
namespace SawtoothRegulator.FactorSearch
open Search

theorem interval_search {bit : ℕ → ℕ → Bool} {p floor ceiling : ℕ}
    (reliable : ∀ a m, floor≤a → m≤ceiling → (bit a m=true ↔ a≤p ∧ p≤m))
    (k a b : ℕ) (small : b-a<2^k) (flo : floor≤a) (below : a≤p)
    (above : p≤b) (ceil : b≤ceiling) : locate bit k a b=p := by
  induction k generalizing a b with
  | zero => simp only [locate,pow_zero] at *; omega
  | succ k ih =>
    rw [pow_succ] at small; simp only [locate]
    have cert := reliable a ((a+b)/2) flo (by omega)
    split
    next hit => have m := cert.mp hit; exact ih a _ (by omega) flo below m.2 (by omega)
    next miss =>
      have right : (a+b)/2<p := by
        by_contra! bad; exact miss (cert.mpr ⟨below,bad⟩)
      exact ih _ b (by omega) (by omega) (by omega) above ceil

theorem factor_from_exact_parity {p q b : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : q<p)
    (odd : p%2=1) (qlow : 2^b≤q) (phigh : p<2^(b+1)) :
    locate (parityBit (p*q)) (b+1) ((p*q).sqrt+1) (2^(b+1)-1)=p := by
  have rootq : q≤(p*q).sqrt := Nat.le_sqrt.mpr (Nat.mul_le_mul_right q pq.le)
  have rootp : (p*q).sqrt<p := Nat.sqrt_lt.mpr (Nat.mul_lt_mul_of_pos_left pq hp.pos)
  have ub : 2^(b+1)-1<2*q := by rw [pow_succ]; omega
  let L := (p*q).sqrt+1
  let U := 2^(b+1)-1
  apply interval_search (floor:=L) (ceiling:=U)
  · intro a m fa mc
    exact parity_bit_correct hp hq pq (by dsimp [L] at fa; omega) (mc.trans_lt ub) odd
  · have pos : 0<2^(b+1) := by positivity
    omega
  · rfl
  · omega
  · omega
  · rfl

theorem odd_count_prefix (n : ℕ) :
    ((Finset.range n).filter (fun x => x%2=1)).card=n/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one,Finset.filter_insert]
    by_cases h : n%2=1
    · simp [h,show n∉(Finset.range n).filter (fun x=>x%2=1) by simp,ih]; omega
    · simp [h,ih]; omega

end SawtoothRegulator.FactorSearch
