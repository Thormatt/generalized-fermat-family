module

public import Proofs.Beal.VariableOrbitShiftCompare

/-! # A nonvanishing shifted axis trace in every odd residue degree

For p at least seven at least one pair of opposite shifts avoiding
zero and both neighbors has nonzero trace at the given tame root.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftNonzero
open VariableOrbitShiftTangent (traced)

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {K : Type*} [Field K] [Finite K] [Algebra (ZMod q) K] {w : K}

theorem live (hw : IsPrimitiveRoot w p) (large : 7≤p)
    (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
    (odd : Odd (Module.finrank (ZMod q) K)) :
    ∃ h : ZMod p, h≠0 ∧ h≠1 ∧ h≠ -1 ∧ traced q w h 1 ≠ 0 := by
  by_contra! supp
  have gt : 2<p := lt_of_lt_of_le (by decide) large
  obtain ⟨_,form⟩ := VariableOrbitShiftSupport.shape hw gt supp
  obtain ⟨ne,identity⟩ := VariableOrbitShiftSquare.global hw gt ord odd form
  exact VariableOrbitShiftCompare.impossible hw large ne identity

#print axioms live

end Proofs.Beal.VariableOrbitShiftNonzero
