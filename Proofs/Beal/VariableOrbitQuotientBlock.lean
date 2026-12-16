module

public import Proofs.Beal.VariableOrbitQuotientFields
import Mathlib.Tactic

/-! # One projected obstruction for a line with arbitrary resonant places -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitQuotientBlock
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
open VariableOrbitUnitQuotient (Modulo)
open VariableOrbitLinePreimage (Restrict)
open VariableOrbitQuotientTransfer (Valid)
open VariableOrbitPairFields (fixed preserve relative period member)

variable (B : Subgroup (PowerClasses q K)) {g w : ℕ} (ℓ : Fin n → ℕ)
    (t : Fin n → PowerClasses q K)
local notation "d" => cl q e (η q ho hz br)

theorem blocked
    (res : ∀ j, (0<ℓ j ∧ (g:ZMod q)^(w+ℓ j)=g) → t j ∈ B)
    (st : ∀ v, powerMap q C.f v ∈ B → powerMap q C.f (act q C.S v) ∈ B)
    {u : List (ℕ × ℤ)} (valid : Valid p q n u)
    (det : Modulo (G:=PowerClasses q L) (F:=PowerClasses q K)
      (act q C.τ.toRingEquiv) (act q C.J) (act q C.S) (powerMap q C.f) B
      (· ∈ supported p q L) C.b (C.projected u)) :
    VariableOrbitLineBlock.Blocked (K:=fun _ => K) q g w β i ℓ t c := by
  let v : Lˣ := Units.map (e).toMonoidHom (η q ho hz br)
  refine ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    C.τ,C.J.toRingHom,v,fun j => C.f.comp (C.ρ^j.val).toRingHom,
    C.degree,C.nt,C.killed,C.onBase,C.neg,
    Chain.branchValue (ho:=ho) (hz:=hz) (br:=br) (q:=q) (L:=L),C.place,?_⟩
  rintro ⟨x,m,hm,eq,good,lines⟩
  exact VariableOrbitQuotientFields.excluded C B ℓ t res st valid det good hm eq lines

#print axioms blocked

end
end Proofs.Beal.VariableOrbitQuotientBlock
