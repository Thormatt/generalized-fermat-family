module

public import Proofs.Beal.VariableOrbitSumBlock
import Mathlib.Tactic

/-! # Cancellation of affine shifts at paired embeddings -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSumOffset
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
local notation "d" => cl q e (η q ho hz br)

open VariableOrbitLastPreimage (Restrict)
open VariableOrbitUnitQuotient (Modulo)
open VariableOrbitQuotientTransfer (Valid)
open VariableOrbitPairFields (fixed preserve relative period member)

open VariableOrbitFixedLines (Data sign_fixed)
variable (C : Data L ho hz br c i) (B : Subgroup (PowerClasses q K))

variable [CharZero K] (b : Fin n → K) (t a : Fin n → PowerClasses q K)
open VariableOrbitSumBlock (test)
open VariableOrbitSumAffine (eval indices)

def place (j : Fin n) := C.f.comp (C.ρ^j.val).toRingHom
def charge (j : Fin n) := VariableOrbitSumPaired.offset q (b j) (e β) (a j) (place C j)

omit [CharZero E] [Fact p.Prime] [Fact q.Prime] in
theorem cancel_sum (u : List (Fin n × ℤ))
    (nb : ∀ j, b j≠0) (torsion : ∀ r ∈ u, t r.1 ^ r.2 ∈ B)
    (cancel : eval (F:=PowerClasses q K) (charge C b a) u ∈ B)
    {x : PowerClasses q L}
    (pos : ∀ j, Restrict q (b j) (e β) (t j) (a j) (place C j) x)
    (opp : ∀ j, Restrict q (b j) (e β) (t j) (a j) ((place C j).comp C.J.toRingHom) x) :
    powerMap q C.f (word (act q C.ρ) (x/act q C.J x) (indices Fin.val u)) ∈ B := by
  refine VariableOrbitSumAffine.combine (G:=PowerClasses q L) (F:=PowerClasses q K)
    (act q C.ρ) (powerMap q C.f) B (x/act q C.J x) Fin.val u ?_ torsion cancel
  intro j
  rw [VariableOrbitQuotientLine.iterated]
  exact VariableOrbitSumPaired.paired (place C j) C.J (nb j) C.neg (pos j) (opp j)

#print axioms cancel_sum

end
end Proofs.Beal.VariableOrbitSumOffset
