module

public import Proofs.Beal.VariableOrbitQuotientLine
public import Proofs.Beal.VariableOrbitUnitQuotient
import Mathlib.Tactic

/-! # Field obstruction with resonant places retained -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitQuotientFields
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

universe v
theorem projectLine {G : Type*} {F : Type v} [CommGroup G] [CommGroup F]
    (f : G →* F) (A : Subgroup F) (a b : G)
    (h : ∀ {T : Type v} [CommGroup T] (π : F →* T), (∀ y ∈ A, π y=1) →
      ∃ k : ℤ, π (f a)=π (f b)^k) :
    ∃ k : ℤ, VariableOrbitQuotientTransfer.reduce f A a=
      VariableOrbitQuotientTransfer.reduce f A b ^ k :=
  h (QuotientGroup.mk' A) (fun _ hy => (QuotientGroup.eq_one_iff _).mpr hy)

theorem excluded
    (res : ∀ j, (0<ℓ j ∧ (g:ZMod q)^(w+ℓ j)=g) → t j ∈ B)
    (st : ∀ v, powerMap q C.f v ∈ B → powerMap q C.f (act q C.S v) ∈ B)
    {u : List (ℕ × ℤ)} (valid : Valid p q n u)
    (det : Modulo (G:=PowerClasses q L) (F:=PowerClasses q K)
      (act q C.τ.toRingEquiv) (act q C.J) (act q C.S) (powerMap q C.f) B
      (· ∈ supported p q L) C.b (C.projected u))
    {x : PowerClasses q L} {m : ℤ} (hx : Good q (e β) C.J.toRingHom d x)
    (hm : ¬(q:ℤ) ∣ m) (eq : act q C.τ.toRingEquiv x/x=d^m)
    (lines : ∀ j : Fin n, Restrict q g w (ℓ j) (t j)
      (C.f.comp (C.ρ^j.val).toRingHom) x d) : False := by
  have base := fixed (q:=q) ho hz e br C.sz
  have jr : Function.Commute (act q C.J) (act q C.ρ) := VariableOrbitInflation.commute (q:=q) C.J C.ρ C.jr
  have sr : Function.Commute (act q C.S) (act q C.ρ) := VariableOrbitInflation.commute (q:=q) C.S C.ρ C.sr
  have js : Function.Commute (act q C.J) (act q C.S) := VariableOrbitInflation.commute (q:=q) C.J C.S C.js
  have brn : VariableOrbitPairTransfer.Branch (G:=PowerClasses q L)
      (act q C.ρ) (cl q e (H hz)) d :=
    VariableOrbitBranchAction.branch ho hz C.odd C.different e C.ρ C.rot br
  refine VariableOrbitQuotientTransfer.excluded (G:=PowerClasses q L) (F:=PowerClasses q K)
    (act q C.ρ) (supported p q L) (act q C.J) (act q C.S) (act q C.τ.toRingEquiv)
    (powerMap q C.f) B (preserve C.ρ) jr sr (relative C.tr) C.cop C.odd.coprime_two_left
    (fun _ => VariableKernel.classes_exponent _) brn (fixed ho hz e br (C.τ.commutes _))
    (VariableOrbitBranchAction.period hz C.odd C.different e C.ρ C.rot n) valid det C.w
    (period C.ord) (preserve C.S) js (relative C.ts) st (member ho hz e br hx)
    ?sign base hm eq ?line
  case sign =>
    obtain ⟨a,sign⟩ := hx.2
    change x * act q C.J x = d ^ a at sign
    rw [sign,map_zpow,base]
  case line =>
    intro j hj
    apply projectLine (G:=PowerClasses q L) (F:=PowerClasses q K)
    intro T inst π kill
    exact VariableOrbitQuotientLine.line C.f C.ρ B π kill j (res ⟨j,hj⟩) (lines ⟨j,hj⟩)

#print axioms excluded

end
end Proofs.Beal.VariableOrbitQuotientFields
