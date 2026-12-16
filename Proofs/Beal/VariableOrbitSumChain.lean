module

public import Proofs.Beal.VariableOrbitSumOffset
import Mathlib.Tactic

/-! # A last block from a single cancellation and paired embeddings -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSumChain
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
open VariableOrbitSumOffset (place charge cancel_sum)

def both (j : Fin n × Bool) : L →+* K :=
  if j.2 then (place C j.1).comp C.J.toRingHom else place C j.1

omit [CharZero E] [Fact p.Prime] [Fact q.Prime] [CharZero K] in
theorem paired_place (j : Fin n × Bool) :
    (both C j).comp (algebraMap k L) = i j.1 := by
  unfold both
  split
  · rw [RingHom.comp_assoc,C.onBase]
    exact C.place _
  · exact C.place _

theorem blocked (u : List (Fin n × ℤ))
    (nb : ∀ j, b j≠0) (torsion : ∀ r ∈ u, t r.1 ^ r.2 ∈ B)
    (cancel : eval (F:=PowerClasses q K) (charge C b a) u ∈ B)
    (st : ∀ v, powerMap q C.f v ∈ B → powerMap q C.f (act q C.S v) ∈ B)
    (det : Modulo (G:=PowerClasses q L) (F:=PowerClasses q K)
      (act q C.τ.toRingEquiv) (act q C.J) (act q C.S) (powerMap q C.f) B
      (· ∈ supported p q L) C.b (test C u)) :
    VariableOrbitLastBlock.Blocked (K:=fun _ : Fin n × Bool => K) q β (fun j => i j.1)
      (fun j => b j.1) (fun j => t j.1) (fun j => a j.1) c := by
  let v : Lˣ := Units.map (e).toMonoidHom (η q ho hz br)
  refine ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    C.τ,C.J.toRingHom,v,both C,C.degree,C.nt,C.killed,C.onBase,C.neg,
    VariableOrbitPlaceChain.Chain.branchValue (ho:=ho) (hz:=hz)
      (br:=br) (q:=q) (L:=L),paired_place C,?_⟩
  rintro ⟨x,m,hm,eq,good,lines⟩
  exact VariableOrbitSumBlock.excluded C B u st det good hm eq
    (cancel_sum C B b t a u nb torsion cancel
      (fun j => lines (j,false)) (fun j => lines (j,true)))

#print axioms paired_place
#print axioms blocked

end
end Proofs.Beal.VariableOrbitSumChain
