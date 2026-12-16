module

public import Proofs.Beal.VariableOrbitPlaceChain
import Mathlib.Tactic

/-! # One two-moment detector gives a block on a prescribed chain -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMomentBlock
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableCover VariableLocalization VariableCusp
open VariableOrbitBranchUnit VariableOrbitSevenVirtual
open VariableOrbitBranchAction (cl)
open VariableOrbitSymbolAction (act)
open VariableOrbitCubicTransfer (Detects)
open VariableOrbitDefectAverage (Weights)
open VariableOrbitPairFields (supported)
open VariableOrbitWordTransfer (word)
open VariableSplitTameArithmetic (Blocked)
open VariableSplitTameLine (OnLine)
open VariableSplitTameSign (Good)

variable {p q n : ℕ} {k E K : Type*} {L : Type} [Field k] [Field E] [Field K]
    [Field L] [NumberField L] [Algebra k E] [Algebra E L] [Algebra k L] [IsScalarTower k E L]
    [CharZero E] [Fact p.Prime] [Fact q.Prime] {z : E}
    {ho : Odd p} {hz : IsPrimitiveRoot z p} {br : Branch}
    {c : PowerClasses q E} {i : Fin n → k →+* K}
local notation "e" => algebraMap E L
local notation "β" => beta p q z br

open VariableOrbitPlaceChain
variable (C : Chain L ho hz br c i)

theorem blocked (u : List (ℕ × ℤ)) (sum : (q:ℤ) ∣ (u.map Prod.snd).sum)
    (width : ∀ t ∈ u, t.1 ≤ n) (extra : (q:ℤ) ∣ VariableOrbitWordMoment.moment u)
    (det : C.Detection (C.projected u)) :
    Blocked (K:=fun _ => K) q β i c := by
  apply C.block
  intro x t hx ht eq lines
  exact VariableOrbitMomentFields.excluded ho hz C.odd C.different e br C.f C.ρ C.J C.S C.τ.toRingEquiv
    C.w C.rot C.sz (C.τ.commutes _) C.ord C.jr C.sr C.js C.tr C.cop C.ts C.stable
    u sum width extra det hx ht eq lines

#print axioms blocked

end
end Proofs.Beal.VariableOrbitMomentBlock
