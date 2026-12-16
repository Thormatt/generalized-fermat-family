module

public import Proofs.Beal.VariableOrbitMomentBlock
import Mathlib.Tactic

/-! # Block from a trace-zero word or the first two places of a chain -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitWordBlock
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

theorem closed (pos : 0<n) (nonres : Nat.Coprime (2^n-1) q)
    (orbit : 2^n ≡ 1 [MOD p] ∨ 2^n+1 ≡ 0 [MOD p])
    (u : List (ℕ × ℤ)) (sum : (q:ℤ) ∣ (u.map Prod.snd).sum)
    (det : C.Detection (C.projected u)) :
    Blocked (K:=fun _ => K) q β i c := by
  apply C.block
  intro x t hx ht eq lines
  exact VariableOrbitWordFields.excluded ho hz C.odd C.different e br C.f C.ρ C.J C.S C.τ.toRingEquiv
    C.w C.rot C.sz (C.τ.commutes _) C.ord C.jr C.sr C.js C.tr C.cop C.ts C.stable
    pos nonres orbit u sum det hx ht eq lines

theorem pair (le : 2 ≤ n) (det : C.Detection (cl q e (D ho hz))) :
    Blocked (K:=fun _ => K) q β i c := by
  apply C.block
  intro x t hx ht eq lines
  refine VariableOrbitPairFields.excluded ho hz C.odd C.different e br C.f C.ρ C.J C.S C.τ.toRingEquiv
    C.w C.rot C.sz (C.τ.commutes _) C.ord C.jr C.sr C.js C.tr C.cop C.ts C.stable
    det hx ht eq ?_ ?_
  · have h := lines 0 (by omega)
    rw [pow_zero] at h
    exact h
  · simpa only [pow_one] using lines 1 (by omega)

#print axioms closed
#print axioms pair

end
end Proofs.Beal.VariableOrbitWordBlock
