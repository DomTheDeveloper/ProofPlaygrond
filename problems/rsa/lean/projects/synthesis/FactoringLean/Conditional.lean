import FactoringAux.Grouping
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.FinRange

/-! Deterministic conditional expectations for a sum of separable integer terms. -/
namespace FactoringLean.Conditional
open Finset
variable {g K : ℕ} {I : Type*} [Fintype I]

abbrev Assignment (g K : ℕ) := Fin g → Fin K

structure Term (g K : ℕ) where
  coeff : ℤ
  weight : Fin g → Fin K → ℤ

def Term.value (t : Term g K) (f : Assignment g K) : ℤ :=
  t.coeff * ∏ i, t.weight i (f i)

def Term.scale (z : ℤ) (t : Term g K) : Term g K := ⟨z*t.coeff,t.weight⟩
def Term.times (t u : Term g K) : Term g K := ⟨t.coeff*u.coeff,fun i a => t.weight i a*u.weight i a⟩
def constant (z : ℤ) : Term g K := ⟨z,fun _ _ => 1⟩
def indicator (i : Fin g) (a : Fin K) : Term g K :=
  ⟨1,fun j b => if j=i then (if b=a then 1 else 0) else 1⟩

@[simp] theorem value_scale (z : ℤ) (t : Term g K) (f : Assignment g K) :
    (t.scale z).value f=z*t.value f := by simp [Term.value,Term.scale,mul_assoc]
@[simp] theorem value_times (t u : Term g K) (f : Assignment g K) :
    (t.times u).value f=t.value f*u.value f := by simp [Term.value,Term.times,Finset.prod_mul_distrib]; ring
@[simp] theorem value_constant (z : ℤ) (f : Assignment g K) :
    (constant z).value f=z := by simp [Term.value,constant]
@[simp] theorem value_indicator (i : Fin g) (a : Fin K) (f : Assignment g K) :
    (indicator i a).value f=if f i=a then 1 else 0 := by
  simp [indicator,Term.value,Finset.prod_ite_eq']

/-- Sum over all completions, factored into g one-coordinate sums. -/
def Term.mass (t : Term g K) (S : Finset (Fin g)) (f : Assignment g K) : ℤ :=
  t.coeff * ∏ j, if j∈S then ∑ a, t.weight j a else t.weight j (f j)

@[simp] theorem mass_empty (t : Term g K) (f : Assignment g K) :
    t.mass ∅ f = t.value f := by simp [Term.mass,Term.value]

theorem mass_univ (t : Term g K) (f : Assignment g K) :
    t.mass univ f = ∑ h : Assignment g K, t.value h := by
  simp only [Term.mass,mem_univ,ite_true,Term.value,← Finset.mul_sum]
  rw [Fintype.prod_sum]

theorem split_term (t : Term g K) (S : Finset (Fin g)) (f : Assignment g K) (i : Fin g)
    (hi : i ∉ S) :
    ∑ a, t.mass S (Function.update f i a) = t.mass (insert i S) f := by
  let other := ∏ j ∈ univ.erase i, if j∈S then ∑ a, t.weight j a else t.weight j (f j)
  have left (a : Fin K) : t.mass S (Function.update f i a) = (t.coeff*other)*t.weight i a := by
    unfold Term.mass
    rw [← prod_erase_mul univ _ (mem_univ i)]
    have hprod : (∏ j ∈ univ.erase i, if j∈S then ∑ b, t.weight j b else
        t.weight j (Function.update f i a j)) = other := by
      apply prod_congr rfl
      intro j hj
      simp only [Function.update_of_ne (mem_erase.mp hj).1]
    rw [hprod,ite_eq_right hi,Function.update_self,mul_assoc]
  have right : t.mass (insert i S) f = (t.coeff*other)*(∑ a, t.weight i a) := by
    unfold Term.mass
    rw [← prod_erase_mul univ _ (mem_univ i)]
    have hprod : (∏ j ∈ univ.erase i, if j∈insert i S then ∑ b, t.weight j b else t.weight j (f j)) = other := by
      apply prod_congr rfl
      intro j hj
      simp only [mem_insert, (mem_erase.mp hj).1, false_or]
    rw [hprod,ite_eq_left (mem_insert_self ..), mul_assoc]
  simp_rw [left]
  rw [right,Finset.mul_sum]

def total (P : I → Term g K) (S : Finset (Fin g)) (f : Assignment g K) : ℤ :=
  ∑ i, (P i).mass S f

def value (P : I → Term g K) (f : Assignment g K) : ℤ := ∑ i, (P i).value f

theorem total_univ (P : I → Term g K) (f : Assignment g K) :
    total P univ f = ∑ h : Assignment g K, value P h := by
  simp only [total,mass_univ,value]
  exact Finset.sum_comm

private theorem split_total (P : I → Term g K) (S : Finset (Fin g)) (f : Assignment g K)
    (i : Fin g) (hi : i∉S) :
    ∑ a, total P S (Function.update f i a) = total P (insert i S) f := by
  unfold total
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun t _ => split_term (P t) S f i hi)

private def cheapest {α : Type*} (score : α → ℤ) (seed : α) : List α → α
  | [] => seed
  | x::xs => let y := cheapest score seed xs; if score x ≤ score y then x else y

private theorem cheapest_le {α : Type*} (score : α → ℤ) (seed : α) (xs : List α)
    (x : α) (hx : x∈xs) : score (cheapest score seed xs) ≤ score x := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    simp only [List.mem_cons] at hx
    simp only [cheapest]
    split_ifs with h
    · rcases hx with rfl | hx
      · exact le_rfl
      · exact h.trans (ih hx)
    · rcases hx with rfl | hx
      · exact (le_of_not_ge h)
      · exact ih hx

/-- Assign one vertex at a time, minimizing its conditional sum. -/
def fill (P : I → Term g K) (seed : Fin K) (f : Assignment g K) :
    List (Fin g) → Assignment g K
  | [] => f
  | i::xs =>
    let score := fun a => total P xs.toFinset (Function.update f i a)
    let a := cheapest score seed (List.finRange K)
    fill P seed (Function.update f i a) xs

theorem fill_below (P : I → Term g K) (seed : Fin K) (f : Assignment g K)
    (xs : List (Fin g)) (hn : xs.Nodup) (limit : ℤ)
    (h : total P xs.toFinset f < limit * (K:ℤ)^xs.length) :
    value P (fill P seed f xs) < limit := by
  induction xs generalizing f with
  | nil => simpa [fill,total,value] using h
  | cons i xs ih =>
    obtain ⟨hni,hnXs⟩ := List.nodup_cons.mp hn
    let score := fun a => total P xs.toFinset (Function.update f i a)
    let best := cheapest score seed (List.finRange K)
    have hminimal := Finset.sum_le_sum (s := (univ : Finset (Fin K)))
      (fun a _ => cheapest_le score seed (List.finRange K) a (List.mem_finRange a))
    have he : (score best)*(K:ℤ) ≤ total P (insert i xs.toFinset) f := by
      simpa only [score, best, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_comm (K:ℤ), split_total P xs.toFinset f i (by simpa using hni)] using hminimal
    have hK : (0:ℤ)<K := by exact_mod_cast seed.pos
    simp only [List.toFinset_cons,List.length_cons,pow_succ,←mul_assoc] at h
    exact ih _ hnXs (lt_of_mul_lt_mul_right (lt_of_le_of_lt he h) hK.le)

def minimize (P : I → Term g K) (seed : Fin K) : Assignment g K :=
  fill P seed (fun _ => seed) (List.finRange g)

theorem minimize_below (P : I → Term g K) (seed : Fin K) (limit : ℤ)
    (h : (∑ f : Assignment g K, value P f) < limit*(K:ℤ)^g) :
    value P (minimize P seed) < limit := by
  apply fill_below _ _ _ _ (List.nodup_finRange _) _
  have hs : (List.finRange g).toFinset = Finset.univ := by ext i; simp [List.mem_finRange]
  simpa only [hs,total_univ,List.length_finRange] using h

/-- Store the completed coloring together with its comparison count. Keeping the result in
a data object lets callers query many vertices without rerunning the selection. -/
structure Selection (g K : ℕ) where
  coloring : Assignment g K
  scoreCalls : ℕ

private def countedCheapest {α : Type*} (f : α → ℤ) (seed : α) : List α → α × ℕ
  | [] => (seed,0)
  | a::xs =>
    let best := countedCheapest f seed xs
    (if f a ≤ f best.1 then a else best.1, best.2+2)

private theorem countedCheapest_eq {α : Type*} (f : α → ℤ) (seed : α) (xs : List α) :
    countedCheapest f seed xs = (cheapest f seed xs, 2*xs.length) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [countedCheapest,cheapest,ih,Nat.mul_add]

def materialize (P : I → Term g K) (seed : Fin K) (f : Assignment g K) :
    List (Fin g) → Selection g K
  | [] => ⟨f,0⟩
  | i::xs =>
    let score := fun a => total P xs.toFinset (Function.update f i a)
    let best := countedCheapest score seed (List.finRange K)
    let result := materialize P seed (Function.update f i best.1) xs
    ⟨result.coloring,best.2+result.scoreCalls⟩

theorem materialize_eq (P : I → Term g K) (seed : Fin K) (f : Assignment g K) (xs : List (Fin g)) :
    materialize P seed f xs = ⟨fill P seed f xs, 2*K*xs.length⟩ := by
  induction xs generalizing f with
  | nil => rfl
  | cons i xs ih =>
    simp [materialize,fill,countedCheapest_eq,ih,Nat.mul_add, Nat.add_comm]

end FactoringLean.Conditional
