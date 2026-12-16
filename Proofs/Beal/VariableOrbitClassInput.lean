module

public import Proofs.Beal.VariableOrbitClassMinus
import Mathlib.Tactic

/-! # Turning a full Jacobi conjugation certificate into the base class test -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitClassInput
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open NumberField VariableClassAction
open VariableOrbitRaySlopeCharacter (aut root)
variable {p q : ℕ} [hp : Fact p.Prime]
local notation "U" => (ZMod p)ˣ
open VariableOrbitJacobiLinear
open VariableQuotient (j jO)
variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {p} ℚ K] {z : K} (hz : IsPrimitiveRoot z p)
include hz

theorem of_inverse (large : 2<p) (odd : Odd q) {L : ℕ → ℕ} (test : Certificate q (-1:U) L) :
    VariableQuotient.NoInvertedClasses q K := by
  intro I kill inv
  exact VariableOrbitClassMinus.minus hz large odd test kill (action_inverted K _ I inv)

#print axioms of_inverse

end
end Proofs.Beal.VariableOrbitClassInput
