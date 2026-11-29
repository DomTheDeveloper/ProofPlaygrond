import FactoringLean.Window
import FactoringLean.Search

namespace FactoringLean.Lehman

/-- The integer endpoints of the public window. The lower endpoint may include one extra
integer; the square test explicitly checks the lower edge. -/
def low (N k : ℕ) := Nat.sqrt (4*k*N)
def high (N Q k : ℕ) :=
  (N*(8*(Q+1)^2*k+1)^2 / (16*(Q+1)^4*k)).sqrt

def squareAt (N k u : ℕ) : Bool :=
  let D := u^2-4*k*N
  decide (4*k*N ≤ u^2 ∧ D.sqrt^2 = D)

def check (N Q k : ℕ) : Bool :=
  decide (0 < k ∧ k ≤ 2*Q^2) &&
    (List.range (high N Q k + 1 - low N k)).any fun j => squareAt N k (low N k+j)

private theorem squareAt_spec (N k u : ℕ) :
    squareAt N k u = true ↔ ∃ v, u^2=4*k*N+v^2 := by
  simp only [squareAt,decide_eq_true_eq]
  constructor
  · rintro ⟨hlo,he⟩
    exact ⟨(u^2-4*k*N).sqrt,by omega⟩
  · rintro ⟨v,he⟩
    have hv : u^2-4*k*N=v^2 := by omega
    rw [hv,Nat.sqrt_eq']
    exact ⟨by omega,rfl⟩

theorem check_iff (N Q k : ℕ) : check N Q k = true ↔ Hit N Q k := by
  simp only [check, Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.mem_range]
  constructor
  · rintro ⟨⟨hk,hdom⟩,j,hj,hjSq⟩
    obtain ⟨v,hv⟩ := (squareAt_spec ..).1 hjSq
    have hu : low N k+j ≤ high N Q k := by omega
    have hden : 0 < 16*(Q+1)^4*k := by positivity
    have ha := (Nat.le_div_iff_mul_le hden).1 (Nat.le_sqrt'.1 hu)
    refine ⟨_,v,⟨hk,hdom,?_⟩,hv⟩
    exact_mod_cast (by simpa only [mul_comm ((low N k+j)^2)] using ha :
      16*(Q+1)^4*k*(low N k+j)^2 ≤ N*(8*(Q+1)^2*k+1)^2)
  · rintro ⟨u,v,⟨hk,hd,hu⟩,he⟩
    have hn : 16*(Q+1)^4*k*u^2 ≤ N*(8*(Q+1)^2*k+1)^2 := by exact_mod_cast hu
    have hden : 0 < 16*(Q+1)^4*k := by positivity
    have hub : u ≤ high N Q k := Nat.le_sqrt'.2 ((Nat.le_div_iff_mul_le hden).2
      (by simpa only [mul_comm (u^2)] using hn))
    have hl : low N k ≤ u := by
      unfold low
      have hle : 4*k*N ≤ u^2 := by omega
      simpa using Nat.sqrt_le_sqrt hle
    refine ⟨⟨hk,hd⟩,u-low N k,by omega,?_⟩
    rw [Nat.add_sub_of_le hl]
    exact (squareAt_spec ..).2 ⟨v,he⟩

def publicHits (N Q : ℕ) : List ℕ := (List.range (2*Q^2+1)).filter (check N Q)

theorem mem_publicHits (N Q k : ℕ) : k ∈ publicHits N Q ↔ Hit N Q k := by
  simp only [publicHits,List.mem_filter,List.mem_range,check_iff]
  exact ⟨And.right,fun h => ⟨by obtain ⟨_,_,hw,_⟩ := h; have := hw.2.1; omega,h⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem sharp_four : publicHits 34206439 9 = [2,91,120,153] := by decide +kernel

end FactoringLean.Lehman

namespace FactoringLean.Examples

def exactTrace667 := [13,19,22,24,23].map (fun t : ℕ => (t,(signedBinom 667 t).val))

set_option maxRecDepth 10000 in
theorem historicTrace : exactTrace667 = [(13,1),(19,1),(22,1),(24,639),(23,639)] := by
  unfold exactTrace667 signedBinom
  rw [Nat.choose_eq_fast_choose]
  decide +kernel

/-- The fixed-depth dyadic implementation uses another valid bisection convention. -/
theorem dyadicTrace :
    (Search.publicSearch 667).probes = [(15,false),(23,true),(19,false),(21,false),(22,false)] := by
  unfold Search.publicSearch direction signedBinom
  rw [Nat.choose_eq_fast_choose]
  decide +kernel

end FactoringLean.Examples
