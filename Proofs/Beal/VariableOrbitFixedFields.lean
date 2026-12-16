module

public import Proofs.Beal.VariableOrbitFixedLines
import Mathlib.Tactic

/-! # Use a doubled word modulo all allowed local affine errors -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitFixedFields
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

theorem excluded
    (terms : ∀ j : Fin n, t j ∈ B ∧ a j ∈ B ∧
      powerMap q (C.f.comp (C.ρ^j.val).toRingHom) d ∈ B)
    (st : ∀ v, powerMap q C.f v ∈ B → powerMap q C.f (act q C.S v) ∈ B)
    {u : List (ℕ × ℤ)} (valid : Valid p q n u)
    (det : Modulo (G:=PowerClasses q L) (F:=PowerClasses q K)
      (act q C.τ.toRingEquiv) (act q C.J) (act q C.S) (powerMap q C.f) B
      (· ∈ supported p q L) C.b (projected C u))
    {x : PowerClasses q L} {m : ℤ} (hx : Good q (e β) C.J.toRingHom d x)
    (hm : ¬(q:ℤ) ∣ m) (eq : act q C.τ.toRingEquiv x/x=d^m)
    (lines : ∀ j : Fin n, Restrict q (b j) (e β) (t j) (a j)
      (C.f.comp (C.ρ^j.val).toRingHom) x) : False := by
  have jr : Function.Commute (act q C.J) (act q C.ρ) :=
    VariableOrbitInflation.commute (q:=q) C.J C.ρ C.jr
  have sr : Function.Commute (act q C.S) (act q C.ρ) :=
    VariableOrbitInflation.commute (q:=q) C.S C.ρ C.sr
  have js : Function.Commute (act q C.J) (act q C.S) :=
    VariableOrbitInflation.commute (q:=q) C.J C.S C.js
  have brn : VariableOrbitPairTransfer.Branch (G:=PowerClasses q L)
      (act q C.ρ) (cl q e (H hz)) d :=
    VariableOrbitBranchAction.branch ho hz C.odd C.different e C.ρ C.rot br
  have px := member ho hz e br hx
  obtain ⟨j,sign⟩ := hx.2
  change x * act q C.J x = d ^ j at sign
  refine VariableOrbitFixedTransfer.excluded (G:=PowerClasses q L) (F:=PowerClasses q K)
    (act q C.ρ) (supported p q L) (act q C.J) (act q C.S) (act q C.τ.toRingEquiv)
    (powerMap q C.f) B (preserve C.ρ) jr sr (relative C.tr) C.cop C.odd
    (fun _ => VariableKernel.classes_exponent _) brn (fixed ho hz e br (C.τ.commutes _))
    (VariableOrbitBranchAction.period hz C.odd C.different e C.ρ C.rot n) valid det C.w
    (period C.ord) (preserve C.S) js (relative C.ts) st px (preserve C.J x px)
    sign (sign_fixed C) (fixed ho hz e br C.sz) hm eq ?_
  intro j hj
  obtain ⟨ht,ha,hd⟩ := terms ⟨j,hj⟩
  refine ⟨local_mem C B ⟨j,hj⟩ ht ha (lines ⟨j,hj⟩),?_⟩
  rw [VariableOrbitQuotientLine.iterated]
  exact hd

#print axioms excluded

end
end Proofs.Beal.VariableOrbitFixedFields
