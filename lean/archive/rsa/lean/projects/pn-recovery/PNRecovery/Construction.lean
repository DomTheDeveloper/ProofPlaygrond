module
public import PNRecovery.Block
public import Mathlib.Data.Nat.Sqrt

@[expose] public section
/-! # Executable certificate construction
By Dom the Developer. The inputs contain no factor labels. -/
namespace PNRecovery.Construction
open PNRecovery.Block

def scaledRoot (N Q u : ℕ) : ℕ := Nat.sqrt (Q^2*(N+u^2))
def slopeNumerator (N Q u h : ℕ) : ℤ :=
  (scaledRoot N Q (u+h) : ℤ)-scaledRoot N Q u
def radicand (N Q u h : ℕ) : ℤ :=
  (N : ℤ)*(((Q : ℤ)*h)^2-(slopeNumerator N Q u h)^2)
def lowerRoot (N Q u h : ℕ) : ℤ := Nat.sqrt (radicand N Q u h).toNat
def upperIntercept (N Q u h : ℕ) : ℤ :=
  ((scaledRoot N Q u : ℤ)+1)*h-slopeNumerator N Q u h*u

theorem upper_square (N Q u : ℕ) :
    (Q : ℤ)^2*((N : ℤ)+(u : ℤ)^2)≤((scaledRoot N Q u : ℤ)+1)^2 := by
  have h := (Nat.lt_succ_sqrt' (Q^2*(N+u^2))).le
  dsimp [scaledRoot]
  exact_mod_cast h

theorem lower_square (N Q u h : ℕ) (hr : 0≤radicand N Q u h) :
    (lowerRoot N Q u h)^2≤radicand N Q u h := by
  have hsq : ((Nat.sqrt (radicand N Q u h).toNat : ℕ) : ℤ)^2≤
      ((radicand N Q u h).toNat : ℤ) := by exact_mod_cast Nat.sqrt_le' _
  have hc : ((radicand N Q u h).toNat : ℤ)=radicand N Q u h := by omega
  simpa [lowerRoot,hc] using hsq

def fromSquareRoots (N Q u h : ℕ) (hN : 0<N) (hQ : 0<Q) (hh : 0<h)
    (hr : 0≤radicand N Q u h)
    (ha : 2*(upperIntercept N Q u h-lowerRoot N Q u h)<24*(Q : ℤ)) :
    Certificate (N : ℤ) where
  u := u
  h := h
  Q := Q
  A := scaledRoot N Q u
  B := scaledRoot N Q (u+h)
  C := lowerRoot N Q u h
  N_pos := by exact_mod_cast hN
  h_pos := by exact_mod_cast hh
  Q_pos := by exact_mod_cast hQ
  A_upper_nonneg := by omega
  B_upper_nonneg := by omega
  upper_left := upper_square N Q u
  upper_right := by simpa using upper_square N Q (u+h)
  lower_square := by simpa [radicand,slopeNumerator] using lower_square N Q u h hr
  area_test := by simpa [upperIntercept,slopeNumerator] using ha

/-- A successful result carries all proofs required by the block reduction. -/
def buildBlock (N u h : ℕ) : Option (Certificate (N : ℤ)) :=
  if hN : 0<N then
    if hh : 0<h then
      let Q := 32*N
      if hr : 0≤radicand N Q u h then
        if ha : 0≤2*(upperIntercept N Q u h-lowerRoot N Q u h) ∧
            2*(upperIntercept N Q u h-lowerRoot N Q u h)<24*(Q : ℤ) then
          some (fromSquareRoots N Q u h hN (by dsimp [Q]; omega) hh hr ha.2)
        else none
      else none
    else none
  else none

theorem buildBlock_fields {N u h : ℕ} {c : Certificate (N : ℤ)}
    (hs : buildBlock N u h=some c) : c.u=u ∧ c.h=h ∧ c.Q=32*N := by
  unfold buildBlock at hs
  split_ifs at hs; simp_all [fromSquareRoots]
  obtain ⟨_,_,rfl⟩ := hs
  exact ⟨rfl,rfl,rfl⟩

theorem buildBlock_covers {N u h : ℕ} {c : Certificate (N : ℤ)}
    (hs : buildBlock N u h=some c) {t y : ℤ}
    (ht : (u : ℤ)≤t ∧ t≤(u : ℤ)+h) (hy : 0≤y) (he : y^2-t^2=N) :
    PNRecovery.Lattice.InParallelStrip u h (32*(N : ℤ)) c.r c.C c.J t y := by
  have hf := buildBlock_fields hs
  have hc := Block.covers c (by simpa [hf.1,hf.2.1] using ht) hy he
  simpa [hf.1,hf.2.1,hf.2.2] using hc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem accepted_example : (buildBlock 2021 2 4).isSome=true := by decide +kernel

end PNRecovery.Construction
