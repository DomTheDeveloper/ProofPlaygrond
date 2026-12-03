module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

/-!
# Exact counting with a Boolean oracle

A finite deterministic binary decision tree can learn an arbitrary predicate
only by querying individual coordinates. The evaluation records each query
and answer, including repetitions. If the tree returns the exact number of
true coordinates for every Boolean predicate on a finite domain, every
coordinate must occur in the transcript of every evaluation.

The proof changes one unqueried bit. Agreement on the original query path
preserves the entire adaptive transcript and output, whereas changing that
bit changes the required count. Thus the number of queries is at least the
cardinality of the domain, even on the all-false input.

The universal quantifier over arbitrary predicates is essential. These are
query bounds for this deterministic finite black-box model, not bounds for
structured quadratic predicates, arithmetic descriptions, implicit counting,
randomized methods, bit-operation time, or integer factoring.
-/

@[expose] public section

namespace QuadraticResidueStructure

universe u v

/-- A finite deterministic tree. A query branches on one Boolean answer;
leaves carry outputs that do not make further oracle calls. -/
inductive OracleTree (α : Type u) (β : Type v) where
  | leaf (value : β)
  | query (coordinate : α) (onFalse onTrue : OracleTree α β)

/-- Evaluate the tree and retain the ordered query/answer transcript.
Repeated queries remain repeated entries in the transcript. -/
def oracleRun {α : Type u} {β : Type v} :
    OracleTree α β → (α → Bool) → List (α × Bool) × β
  | .leaf value, _ => ([], value)
  | .query a onFalse onTrue, test =>
      if test a then
        let rest := oracleRun onTrue test
        ((a, true) :: rest.1, rest.2)
      else
        let rest := oracleRun onFalse test
        ((a, false) :: rest.1, rest.2)

/-- The queried coordinates, in evaluation order and with multiplicity. -/
def oracleQueries {α : Type u} {β : Type v}
    (tree : OracleTree α β) (test : α → Bool) : List α :=
  (oracleRun tree test).1.map Prod.fst

/-- The number of accepted coordinates in a finite domain. -/
def oracleCount {α : Type u} [Fintype α] (test : α → Bool) : ℕ :=
  (Finset.univ.filter (fun a => test a = true)).card

/-- Exactness for every Boolean oracle; no restriction to a structured family. -/
def OracleCounts {α : Type u} [Fintype α] (tree : OracleTree α ℕ) : Prop :=
  ∀ test : α → Bool, (oracleRun tree test).2 = oracleCount test

/-- Change exactly one Boolean coordinate. -/
def flipOracleBit {α : Type u} [DecidableEq α] (test : α → Bool) (a : α) : α → Bool :=
  fun x => if x = a then !(test x) else test x

/-- Agreement only on the original evaluation path already fixes the entire
adaptive transcript and output. Agreement on unvisited branches is unnecessary. -/
theorem oracleRun_eq_of_agree {α : Type u} {β : Type v}
    (tree : OracleTree α β) (first second : α → Bool)
    (agree : ∀ a, a ∈ oracleQueries tree first → first a = second a) :
    oracleRun tree first = oracleRun tree second := by
  induction tree generalizing first second with
  | leaf value => rfl
  | query a onFalse onTrue falseIH trueIH =>
    cases answer : first a with
    | false =>
      have atRoot : first a = second a := agree a (by
        simp [oracleQueries, oracleRun, answer])
      have secondAnswer : second a = false := atRoot.symm.trans answer
      have rest : oracleRun onFalse first = oracleRun onFalse second := by
        apply falseIH
        intro x hx
        apply agree x
        simpa [oracleQueries, oracleRun, answer] using List.mem_cons_of_mem a hx
      simp [oracleRun, answer, secondAnswer, rest]
    | true =>
      have atRoot : first a = second a := agree a (by
        simp [oracleQueries, oracleRun, answer])
      have secondAnswer : second a = true := atRoot.symm.trans answer
      have rest : oracleRun onTrue first = oracleRun onTrue second := by
        apply trueIH
        intro x hx
        apply agree x
        simpa [oracleQueries, oracleRun, answer] using List.mem_cons_of_mem a hx
      simp [oracleRun, answer, secondAnswer, rest]

/-- A single bit flip changes the exact count. This holds at every input,
including inputs whose count is zero or the full domain cardinality. -/
theorem oracleCount_flip_ne {α : Type u} [Fintype α] [DecidableEq α]
    (test : α → Bool) (a : α) :
    oracleCount (flipOracleBit test a) ≠ oracleCount test := by
  have outside :
      (∑ x ∈ (Finset.univ : Finset α).erase a,
        if flipOracleBit test a x = true then 1 else 0) =
      ∑ x ∈ (Finset.univ : Finset α).erase a,
        if test x = true then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro x hx
    simp [flipOracleBit, (Finset.mem_erase.mp hx).1]
  have original := Finset.sum_erase_add (Finset.univ : Finset α)
    (fun x => if test x = true then (1 : ℕ) else 0) (Finset.mem_univ a)
  have changed := Finset.sum_erase_add (Finset.univ : Finset α)
    (fun x => if flipOracleBit test a x = true then (1 : ℕ) else 0)
    (Finset.mem_univ a)
  rw [outside] at changed
  have originalCount :
      (∑ x ∈ (Finset.univ : Finset α).erase a, if test x = true then 1 else 0) +
        (if test a = true then 1 else 0) = oracleCount test := by
    simpa only [oracleCount, Finset.card_filter] using original
  have changedCount :
      (∑ x ∈ (Finset.univ : Finset α).erase a, if test x = true then 1 else 0) +
        (if flipOracleBit test a a = true then 1 else 0) =
          oracleCount (flipOracleBit test a) := by
    simpa only [oracleCount, Finset.card_filter] using changed
  intro same
  cases answer : test a <;>
    simp [flipOracleBit, answer] at originalCount changedCount <;> omega

/-- Every coordinate is queried on every input by a universally exact tree.
Otherwise its unseen-bit flip gives the same run with a different required count. -/
theorem exact_count_queries_all {α : Type u} [Fintype α]
    (tree : OracleTree α ℕ) (correct : OracleCounts tree)
    (test : α → Bool) (a : α) : a ∈ oracleQueries tree test := by
  classical
  by_contra unseen
  have agree : ∀ x, x ∈ oracleQueries tree test → test x = flipOracleBit test a x := by
    intro x hx
    have different : x ≠ a := by
      intro equal
      subst x
      exact unseen hx
    simp [flipOracleBit, different]
  have sameResult := congrArg Prod.snd
    (oracleRun_eq_of_agree tree test (flipOracleBit test a) agree)
  exact oracleCount_flip_ne test a
    ((correct (flipOracleBit test a)).symm.trans (sameResult.symm.trans (correct test)))

/-- The query list has at least as many entries as the domain has elements.
Repeated calls count separately. This applies separately to every oracle input. -/
theorem exact_count_query_lower_bound {α : Type u} [Fintype α]
    (tree : OracleTree α ℕ) (correct : OracleCounts tree) (test : α → Bool) :
    Fintype.card α ≤ (oracleQueries tree test).length := by
  classical
  calc
    Fintype.card α = (Finset.univ : Finset α).card := rfl
    _ ≤ (oracleQueries tree test).toFinset.card := by
      apply Finset.card_le_card
      intro a _
      exact List.mem_toFinset.mpr (exact_count_queries_all tree correct test a)
    _ ≤ (oracleQueries tree test).length := List.toFinset_card_le _

end QuadraticResidueStructure
