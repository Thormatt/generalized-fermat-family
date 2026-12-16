module

public import Proofs.Beal.VariableOrbitFixedFields
import Mathlib.Tactic

/-! # Arithmetic terminal block by a detector modulo local offsets -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitFixedBlock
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

open VariableOrbitFixedLines (Data projected sign_fixed local_mem)
variable (C : Data L ho hz br c i) (B : Subgroup (PowerClasses q K))
  (b : Fin n → K) (t a : Fin n → PowerClasses q K)

theorem blocked
    (terms : ∀ j : Fin n, t j ∈ B ∧ a j ∈ B ∧
      powerMap q (C.f.comp (C.ρ^j.val).toRingHom) d ∈ B)
    (st : ∀ v, powerMap q C.f v ∈ B → powerMap q C.f (act q C.S v) ∈ B)
    {u : List (ℕ × ℤ)} (valid : Valid p q n u)
    (det : Modulo (G:=PowerClasses q L) (F:=PowerClasses q K)
      (act q C.τ.toRingEquiv) (act q C.J) (act q C.S) (powerMap q C.f) B
      (· ∈ supported p q L) C.b (projected C u)) :
    VariableOrbitLastBlock.Blocked (K:=fun _ => K) q β i b t a c := by
  let v : Lˣ := Units.map (e).toMonoidHom (η q ho hz br)
  refine ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    C.τ,C.J.toRingHom,v,fun j => C.f.comp (C.ρ^j.val).toRingHom,
    C.degree,C.nt,C.killed,C.onBase,C.neg,
    VariableOrbitPlaceChain.Chain.branchValue (ho:=ho) (hz:=hz)
      (br:=br) (q:=q) (L:=L),C.place,?_⟩
  rintro ⟨x,m,hm,eq,good,lines⟩
  exact VariableOrbitFixedFields.excluded C B b t a terms st valid det good hm eq lines

#print axioms blocked

end
end Proofs.Beal.VariableOrbitFixedBlock
