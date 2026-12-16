module

public import Proofs.Beal.VariableOrbitSweepVector
import Mathlib.Tactic

/-! # Packed verification of the real circular-unit dual

Only one modular inverse table is checked. The quadratic loop acts on
small natural residues from the two packed rows in radix q.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSweepDual
open VariableFoldedMatrix
open VariableOrbitSweepDigit (lookup data)
open VariableOrbitRayUnitFold (vector)
open VariableOrbitRayUnitDual (Dual)
open VariableOrbitRayUnitRows (vec)
set_option maxHeartbeats 1000000

structure Cert where
  base : ℕ
  digits : ℕ
  row : ℕ
  weights : ℕ
  offset : ℕ

def check (p q : ℕ) (c : Cert) : Bool :=
  VariableOrbitSweepFold.valid p q c.base c.digits &&
  VariableOrbitSweepVector.valid p q c.base c.digits c.row &&
  VariableOrbitRayUnitRows.valid p q (lookup q c.row) (lookup q c.weights) c.offset

noncomputable section
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

theorem certified (c : Cert) (ok : check p q c) :
    ∃ d : DigitData p q, Dual (vector d) (vec p q (lookup q c.weights)) (c.offset:ZMod q) := by
  simp only [check,Bool.and_eq_true] at ok
  have h := VariableOrbitSweepFold.sound ok.1.1
  refine ⟨data h,?_⟩
  rw [VariableOrbitSweepVector.sound h ok.1.2]
  exact VariableOrbitRayUnitRows.sound _ _ _ ok.2

theorem sound (c : Cert) (ok : check p q c) :
    ∃ (d : DigitData p q) (A : ZMod p → ZMod q) (v : ZMod q), Dual (vector d) A v := by
  obtain ⟨d,h⟩ := certified c ok
  exact ⟨d,_,_,h⟩

#print axioms certified
#print axioms sound

end
end Proofs.Beal.VariableOrbitSweepDual
