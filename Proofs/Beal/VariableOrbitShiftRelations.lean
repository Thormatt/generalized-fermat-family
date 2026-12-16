module

public import Proofs.Beal.VariableOrbitShiftNonzero
public import Proofs.Beal.VariableOrbitJacobiAxisTest

/-! # Detection of the shifted profile by a signed inverse -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftRelations
open VariableOrbitShiftTangent (traced anti)
open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitRayObstruction (Relations)

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {L : ℕ → ℕ}
    {K : Type*} [Field K] [Finite K] [Algebra (ZMod q) K] {w : K}

omit [Finite K] in
theorem obstruction (hw : IsPrimitiveRoot w p) (odd : Odd q)
    (test : Certificate q (-1:(ZMod p)ˣ) L) {h : ZMod p} (nz : traced q w h 1 ≠ 0) :
    ¬ Relations (traced q w h) := by
  intro rel
  exact nz (VariableOrbitJacobiAxisTest.detect odd test (anti hw h) rel 1)

theorem live (hw : IsPrimitiveRoot w p) (large : 7≤p)
    (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
    (deg : Odd (Module.finrank (ZMod q) K)) (odd : Odd q)
    (test : Certificate q (-1:(ZMod p)ˣ) L) :
    ∃ h : ZMod p, h≠0 ∧ h≠1 ∧ h≠ -1 ∧ ¬ Relations (traced q w h) := by
  obtain ⟨h,h0,h1,h₂,nz⟩ := VariableOrbitShiftNonzero.live hw large ord deg
  exact ⟨h,h0,h1,h₂,obstruction hw odd test nz⟩

#print axioms obstruction
#print axioms live

end Proofs.Beal.VariableOrbitShiftRelations
