module

public import Proofs.Beal.VariableOrbitLineSpan
public import Proofs.Beal.VariableOrbitRankSpecialize
import Mathlib.Tactic

/-! # The whole endpoint has at most one direction at every division depth -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinRank
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableCover VariableLocalization VariableAmbient VariableWitt
open VariableAwayFields (Range j)
open VariableOrbitRankInvolutions (τ)
open VariableOrbitRankRadical (localMap group)
open VariableOrbitRankAudit (count)
open VariableOrbitRayAuxArtin (Laws)
open VariableOrbitRoom (radical)
open VariableOrbitRoomImages (space)
open scoped Classical
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 240000
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : Range p q)
    {K M : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    [Field M] [Finite M] [CharP M q] (hw : IsPrimitiveRoot w p)
    (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K) (i : K →+* M)
    [ho : Fact (Odd q)]
local notation "θ" => j E h
local notation "τ₀" => powerMap q (RingEquiv.toRingHom (τ E h))
open VariableOrbitLineRank (Visible)
open VariableOrbitRayTame (gal)
open VariableOrbitJacobiLinear (Certificate)
variable {g n m d : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
  {a c : PowerClasses q E}
local notation "σ₀" => AlgEquiv.toRingEquiv (gal h E gen)
local notation "tameOp" => powerMap q (RingEquiv.toRingHom σ₀)
open VariableOrbitRankEligible (Data)
open VariableOrbitRankSpecialize (Geometry)
open VariableSplitThirdChain (D)
variable {G J L C A : Type*} [CommGroup G] [CommGroup J] [CommGroup L] [CommGroup C]
    [CommGroup A] (s : Data G J L C (PowerClasses q E) ((ZMod p)ˣ → PowerClasses q (T q M)))

open VariableOrbitRankFiltration (W)

include ord in
theorem bound (laws : Laws) (rank : count E h ≤ q) (vis : Visible E h hw i)
    (geo : Geometry E h hw i gen s) (ψ : L →* A)
    (inj : Function.Injective (fun y : L => y^q))
    (ker : ∀ x, s.red x=1 → ∃ z, x=z^q)
    (zero : ∀ x, ψ (s.loc x)=1) (ann : ∀ y, ψ y ^ q=1) (m : ℕ) :
    Finite (W q s.loc ψ m) ∧ Nat.card (W q s.loc ψ m) ≤ q := by
  obtain ⟨fin,cap⟩ := VariableOrbitLineRank.bound E h hw ord i laws rank vis
  obtain ⟨f,b⟩ := VariableOrbitRankGlobal.endpoint s
    (VariableOrbitRankSpecialize.compatible E h hw i gen s geo) geo.divide fin
    ψ inj ker zero ann m
  exact ⟨f,b.trans cap⟩

include ord in
theorem order (laws : Laws) (rank : count E h ≤ q) (vis : Visible E h hw i)
    (geo : Geometry E h hw i gen s) (ψ : L →* A)
    (inj : Function.Injective (fun y : L => y^q))
    (ker : ∀ x, s.red x=1 → ∃ z, x=z^q)
    (zero : ∀ x, ψ (s.loc x)=1) (ann : ∀ y, ψ y ^ q=1) (m : ℕ)
    {x₁ x₂ : G} {y₁ y₂ : L}
    (loc₁ : s.loc x₁=y₁^(q^m)) (loc₂ : s.loc x₂=y₂^(q^m)) :
    (∃ n : ℕ, ψ y₂=ψ y₁^n) ∨ ∃ n : ℕ, ψ y₁=ψ y₂^n := by
  by_cases z : ψ y₁=1
  · exact .inr ⟨0,by rw [z,pow_zero]⟩
  obtain ⟨f,b⟩ := bound E h hw ord i gen s laws rank vis geo ψ inj ker zero ann m
  have ma : ψ y₁ ∈ W q s.loc ψ m := ⟨x₁,y₁,rfl,loc₁⟩
  have mb : ψ y₂ ∈ W q s.loc ψ m := ⟨x₂,y₂,rfl,loc₂⟩
  obtain ⟨n,e,_⟩ := VariableOrbitLineSpan.span f b ma (ann y₁) z mb
  exact .inl ⟨n.val,e.symm⟩

#print axioms bound
#print axioms order

end
end Proofs.Beal.VariableOrbitTwinRank
