import Blocks

namespace SparseWitness
open OrderSearch

def secondOrder (k : Nat) := 2^k-1

theorem hit_at_plus {r s d k : Nat} (form : d*r=2^k+1)
    (succ : s+1=2^k) (big : 2<s) : Separates r s (2^k+1) := by
  refine Or.inl ⟨form ▸ Nat.dvd_mul_left r d,?_⟩
  intro yes
  have bad : s∣s+2 := by simpa only [←succ,Nat.add_assoc] using yes
  have low := (Nat.dvd_add_iff_right (Nat.dvd_refl s)).mpr bad
  have := Nat.le_of_dvd (by decide : 0<2) low
  omega

/-- At depth at most k+1 there is exactly one possible successful exponent.
The all-integer conditions replace the analytic addition-chain lower bound. -/
theorem winner {h m J : Nat} (ph : 0<h)
    (large : 2<firstOrder (2^h) m)
    (ratio : 2*(2^h+1)*3^J≤4^J) (enough : 3^J≤m*h+1) :
    let k := h*(2*m+1)
    let r := firstOrder (2^h) m
    let s := secondOrder k
    (∃ xs, Chain (k+1) xs ∧ 2^k+1∈xs ∧ Separates r s (2^k+1)) ∧
    ∀ t xs e, Chain t xs → e∈xs → t≤k+1 → Separates r s e →
      t=k+1 ∧ e=2^k+1 := by
  let k := h*(2*m+1)
  let A := 2^h
  let r := firstOrder A m
  let s := secondOrder k
  change (∃ xs, Chain (k+1) xs ∧ 2^k+1∈xs ∧ Separates r s (2^k+1)) ∧ _
  have form : (A+1)*r=2^k+1 := quotient_form h m
  have ap : 1<A := Nat.one_lt_two_pow (by omega)
  have rp : 2<r := large
  have ar := Nat.mul_le_mul_right r (show 2≤A+1 by omega)
  have succ : s+1=2^k := by dsimp [s,secondOrder]; have := Nat.two_pow_pos k; omega
  have rs : r≤s := by omega
  have sp : 2<s := by omega
  constructor
  · obtain ⟨xs,ch,mem⟩ := plus_chain k
    exact ⟨xs,ch,mem,hit_at_plus form succ sp⟩
  · intro t xs e ch mem short hit
    change t≤k+1 at short
    change Separates r s e at hit
    change t=k+1 ∧ e=2^k+1
    obtain ⟨ep,eb⟩ := chain_bound ch e mem
    have capPow := Nat.pow_le_pow_right (by decide : 0<2) short
    have cap : e≤2*2^k := by rw [Nat.pow_succ] at capPow; omega
    have low : r≤e := by
      rcases hit with ⟨d,_⟩|⟨d,_⟩
      · exact Nat.le_of_dvd ep d
      · exact Nat.le_trans rs (Nat.le_of_dvd ep d)
    have small := short_chain_weight ch mem short low form ratio
    have target : e=2^k+1 := by
      by_cases desired : e=2^k+1
      · exact desired
      · exfalso
        rcases hit with ⟨⟨j,prod⟩,_⟩|⟨⟨j,prod⟩,_⟩
        · rw [Nat.mul_comm] at prod
          have pj : 0<j := by
            by_cases z : j=0
            · simp [z] at prod; omega
            · omega
          have capProd : j*r<(2*(A+1))*r := by
            rw [Nat.mul_assoc,form,←prod]; omega
          have ub := Nat.lt_of_mul_lt_mul_right capProd
          have neq : j≠A+1 := by intro eq; rw [eq,form] at prod; contradiction
          have high := weight_rival h m j ph large pj ub neq
          change m*h+1≤weight (j*r) at high
          rw [←prod] at high
          omega
        · have jlt : j<3 := by
            apply Nat.lt_of_mul_lt_mul_left (a:=s)
            rw [←prod]; omega
          have jw : j=1 ∨ j=2 := by
            by_cases z : j=0
            · simp [z] at prod; omega
            · omega
          have ws : weight s=k := by
            have := weight_complement k s 0 (by omega)
            simpa using this
          have we : weight e=k := by
            rcases jw with z|z
            · simpa [prod,z] using ws
            · simpa [prod,z,Nat.mul_two,weight_double] using ws
          have km : m*h+1≤k := by
            dsimp [k]; rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm,Nat.mul_comm h m]; omega
          omega
    refine ⟨?_,target⟩
    by_cases lt : t≤k
    · have up := Nat.pow_le_pow_right (by decide : 0<2) lt
      omega
    · omega

/-- Concrete uniform threshold for the denominator three. -/
theorem thirds (m : Nat) (hm : 2186≤m) :
    let k := 2*m+1
    let r := firstOrder 2 m
    let s := secondOrder k
    (∃ xs, Chain (k+1) xs ∧ 2^k+1∈xs ∧ Separates r s (2^k+1)) ∧
    ∀ t xs e, Chain t xs → e∈xs → t≤k+1 → Separates r s e →
      t=k+1 ∧ e=2^k+1 := by
  have large : 2<firstOrder (2^1) m := by
    have form := quotient_form 1 m
    simp at form
    have lb := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤2*m+1 by omega)
    change 16≤2^(2*m+1) at lb
    change 2<firstOrder 2 m
    omega
  simpa using winner (h:=1) (m:=m) (J:=7) (by decide) large (by decide)
    (by change 2187≤m*1+1; omega)

/-- Transfer to the factor-revealing GCD for any primes realizing the orders. -/
theorem prime_winner {h m J p q : Nat} (ph : 0<h) (large : 2<firstOrder (2^h) m)
    (ratio : 2*(2^h+1)*3^J≤4^J) (enough : 3^J≤m*h+1)
    (hp : Prime p) (hq : Prime q) (ne : p≠q)
    (rp : IsOrder p (firstOrder (2^h) m)) (sq : IsOrder q (secondOrder (h*(2*m+1)))) :
    let k := h*(2*m+1)
    (∃ xs, Chain (k+1) xs ∧ 2^k+1∈xs ∧ Hit p q (2^k+1)) ∧
    ∀ t xs e, Chain t xs → e∈xs → t≤k+1 → Hit p q e → t=k+1 ∧ e=2^k+1 := by
  obtain ⟨⟨xs,ch,mem,works⟩,only⟩ := winner ph large ratio enough
  exact ⟨⟨xs,ch,mem,(hit_iff_separates hp hq ne rp sq _).mpr works⟩,
    fun t ys e c he st hit => only t ys e c he st ((hit_iff_separates hp hq ne rp sq _).mp hit)⟩

end SparseWitness
#print axioms SparseWitness.winner
#print axioms SparseWitness.thirds
#print axioms SparseWitness.prime_winner
