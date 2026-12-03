import ModularSieve

/-! Chinese remaindering commutes with projecting the product equation onto its sum. -/
namespace Antiprime.ModularSieve

def AllowedSum (R : Type*) [CommRing R] (c : R) :=
  {s : R // ∃ x y : R, x*y=c ∧ x+y=s}

/-- Global legal sums are exactly arbitrary combinations of local legal sums
at coprime moduli. No coprimality of the input with the moduli is needed. -/
noncomputable def sumCrtEquiv (N m k : ℕ) (h : m.Coprime k) :
    AllowedSum (ZMod (m*k)) (N : ZMod (m*k)) ≃
      AllowedSum (ZMod m) (N : ZMod m) × AllowedSum (ZMod k) (N : ZMod k) := by
  let e := ZMod.chineseRemainder h
  have hc : e (N : ZMod (m*k)) = ((N : ZMod m),(N : ZMod k)) := map_natCast e N
  refine
    { toFun := fun s => (⟨(e s.val).1, ?_⟩, ⟨(e s.val).2, ?_⟩)
      invFun := fun s => ⟨e.symm (s.1.val,s.2.val), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · obtain ⟨x,y,hm,hs⟩ := s.property
    exact ⟨(e x).1,(e y).1,
      congrArg Prod.fst ((map_mul e x y).symm.trans ((congrArg e hm).trans hc)),
      congrArg Prod.fst ((map_add e x y).symm.trans (congrArg e hs))⟩
  · obtain ⟨x,y,hm,hs⟩ := s.property
    exact ⟨(e x).2,(e y).2,
      congrArg Prod.snd ((map_mul e x y).symm.trans ((congrArg e hm).trans hc)),
      congrArg Prod.snd ((map_add e x y).symm.trans (congrArg e hs))⟩
  · obtain ⟨x,y,hm,hs⟩ := s.1.property
    obtain ⟨u,v,hn,ht⟩ := s.2.property
    refine ⟨e.symm (x,u), e.symm (y,v),e.injective ?_, e.injective ?_⟩
    · rw [map_mul,e.apply_symm_apply,e.apply_symm_apply,hc]
      exact Prod.ext hm hn
    · rw [map_add,e.apply_symm_apply,e.apply_symm_apply,e.apply_symm_apply]
      exact Prod.ext hs ht
  · intro s
    apply Subtype.ext
    simp
  · intro s
    apply Prod.ext <;> apply Subtype.ext <;> simp

theorem sum_classes_multiply (N m k : ℕ) (h : m.Coprime k) :
    Nat.card (AllowedSum (ZMod (m*k)) (N : ZMod (m*k))) =
      Nat.card (AllowedSum (ZMod m) (N : ZMod m)) *
        Nat.card (AllowedSum (ZMod k) (N : ZMod k)) := by
  rw [Nat.card_congr (sumCrtEquiv N m k h),Nat.card_prod]

end Antiprime.ModularSieve
