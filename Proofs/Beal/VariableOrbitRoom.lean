module

public import Proofs.Beal.VariableOrbitRankAudit
import Mathlib.Tactic

/-! # A uniform smallness condition for the locally trivial signed radicals -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoom
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableCover VariableLocalization VariableAmbient VariableWitt
open VariableOrbitRankInvolutions (τ)
open VariableOrbitRankSplit (both)
open VariableOrbitRankRadical (group)
open VariableOrbitRayAuxArtin (Laws)
open scoped Classical
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : VariableAwayFields.Range p q)
    {K M : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    [Field M] [Finite M] [CharP M q]

abbrev radical (hw : IsPrimitiveRoot w p) (i : K →+* M) :=
  both (U:=PowerClasses q E) (powerMap q (RingEquiv.toRingHom (τ E h))) (group E h hw i)

def Small : Prop :=
  ∀ {K M : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K]
    [Field M] [Finite M] [CharP M q] {w : K} (hw : IsPrimitiveRoot w p),
    orderOf (q:ZMod p) = Module.finrank (ZMod q) K →
    ∀ i : K →+* M, Finite (radical E h hw i) ∧
      Nat.card (radical E h hw i) < q^3

end
end Proofs.Beal.VariableOrbitRoom
