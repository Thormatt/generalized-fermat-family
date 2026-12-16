module

public import Proofs.Beal.VariableOrbitRankNegativeGeometry
public import Proofs.Beal.VariableOrbitRankAudit
import Mathlib.Tactic

/-! # Rank estimates for signed local endpoints modulo the branch lines -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankNegativeEndpoint
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open NumberField VariableCover VariableLocalization
open VariableAwayFields (xi xi_primitive)
open VariableOrbitRayTame (gal)
open VariableSplitThirdChain (D)
open VariableSplitSigned (signedCharacter)
open VariableAmbient VariableWitt
open VariableOrbitRayTraceBranch (small)
open VariableOrbitWittInclude (ext)
open VariableOrbitRankQuotient (ModOut proj)
open VariableOrbitRankNegativeGroup
open VariableOrbitRankNegativePlaces
open VariableOrbitRankNegativeDivision (Virtuality)
open VariableOrbitRankRationalRestrict (Reduced)
open VariableOrbitRankEligible (Data)
open VariableOrbitRankGlobal (Division)

open VariableOrbitRankNegativeData
open VariableOrbitRankNegativeGeometry (geometry)
open VariableOrbitRankNegativeRead (read)
open VariableOrbitRankFiltration (F W)
open VariableOrbitRankAudit (count)
open VariableOrbitRankCharts (Inputs)
open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitRayAuxArtin (Laws)

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [ho : Fact (Odd q)]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] [IsCMField B] {v:B}
    {K M : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    [Field M] [Finite M] [CharP M q]
    (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (hw : IsPrimitiveRoot w p)
    (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
    (i : K →+* M)
local notation "U" => (ZMod p)ˣ
variable {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    (laws : Laws)
    {β : E} [IsDedekindDomain (Cover q (β^2))] (ne : β≠0)
    (hj : VariableAwayFields.j E h β = β) (hs : gal h E gen β = β)
local notation "θ" => RingEquiv.toRingHom (VariableAwayFields.j E h)
local notation "σ₀" => RingEquiv.toRingHom (AlgEquiv.toRingEquiv (gal h E gen))
local notation "ρ₀" => rotateClass (d:=β^2) (xi E h) (IsPrimitiveRoot.pow_eq_one (xi_primitive E h))
local notation "A" => ClassGroup (Cover q (β^2))

variable [∀ t : (ZMod p)ˣ, IsDedekindDomain (Cover q ((f E h hw i t β)^2))]
local notation "f₀" => f E h hw i
local notation "br" => branch E h hw i (β:=β)
local notation "χ₁" => char E h hw i ne

local notation "d" => data E h hw i gen ne hj hs
local notation "ψ" => read E h hw i ne

variable (base : VariableQuotient.NoInvertedClasses q B)
    (virt : Virtuality E h ne) (visible : Visible E h hw i ne)
include hv ord laws base virt visible

theorem audit :
    (Finite (F q (d).loc (d).red 1) ∧ Nat.card (F q (d).loc (d).red 1) ≤ (count E h)^2) ∧
    (∀ m : ℕ, Finite (VariableOrbitRankFiltration.W q (d).loc ψ m) ∧ Nat.card (VariableOrbitRankFiltration.W q (d).loc ψ m) ≤ (count E h)^2) ∧
    (32<p → 2<q → ∀ {l : ℕ → ℕ}, Certificate q (-1:U) l →
      Odd (orderOf (q:ZMod p)) → 2*orderOf (q:ZMod p) = p-1 →
      Inputs (p:=p) (q:=q) w (d).loc ψ → q < count E h) :=
  VariableOrbitRankAudit.audit E h hw ord i gen (d) laws
    (geometry E h hw i gen ne hj hs hv base virt visible) (ψ)
    (VariableOrbitRankNegativePlaces.power E h hw i ne visible)
    (VariableOrbitRankRationalRestrict.divide (q:=q))
    (VariableOrbitRankNegativeRead.zero E h hw i gen ne hj hs hv base virt)
    (VariableOrbitRankNegativeRead.ann E h hw i ne)

theorem endpoint (m : ℕ) :
    Finite (VariableOrbitRankFiltration.W q (d).loc ψ m) ∧ Nat.card (VariableOrbitRankFiltration.W q (d).loc ψ m) ≤ (count E h)^2 :=
  (audit E h hv hw ord i gen laws ne hj hs base virt visible).2.1 m

#print axioms audit
#print axioms endpoint

end
end Proofs.Beal.VariableOrbitRankNegativeEndpoint
