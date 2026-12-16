module

public import Proofs.Beal.VariableOrbitRankSpecialize
import Mathlib.Tactic

/-! # With at most q mixed classes the first kernel and all endpoints have size below q cubed -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankObstruction
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField IsDedekindDomain VariableCover VariableLocalization VariableAmbient VariableWitt
open VariableClassAction (action)
open VariableAwayFields (xi xi_primitive)
open VariableOrbitRayTraceBranch (small)
open VariableOrbitWittInclude (ext)
open VariableOrbitProjectZero (Virtual)
open VariableOrbitRankInvolutions (τ)
open VariableOrbitRankSplit (both plus minus direct dual)
open scoped Classical IsMulCommutative
set_option maxHeartbeats 3500000
set_option maxRecDepth 8500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {K M : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    [Field M] [Finite M] [CharP M q]
    (h : VariableAwayFields.Range p q) (hw : IsPrimitiveRoot w p)
    (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
    (i : K →+* M)
local notation "θ" => VariableAwayFields.j E h
local notation "τ₀" => powerMap q (RingEquiv.toRingHom (τ E h))
open VariableOrbitRankRadical (localMap group)
open VariableOrbitRayAuxArtin (Laws)
variable [ho : Fact (Odd q)]


open VariableOrbitRankEligible (Data)
open VariableOrbitRankGlobal (Division)
open VariableOrbitRankFiltration (F W)
open VariableOrbitRankCyclotomic (mixed)
open VariableOrbitRayTame (gal)
open VariableSplitThirdChain (D)
variable {G J L C A : Type*} [CommGroup G] [CommGroup J] [CommGroup L] [CommGroup C] [CommGroup A]
  {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
  (d : Data G J L C (PowerClasses q E) ((ZMod p)ˣ → PowerClasses q (T q M)))
local notation "σ₀" => AlgEquiv.toRingEquiv (gal h E gen)

open VariableOrbitRankSpecialize (Geometry)
variable (laws : Laws) (geo : Geometry E h hw i gen d) (ψ : L →* A)
  (inj : Function.Injective (fun y : L => y^q))
  (ker : ∀ x, d.red x=1 → ∃ z, x=z^q)
  (zero : ∀ x, ψ (d.loc x)=1) (ann : ∀ y, ψ y ^ q=1)
  (rank : Nat.card (mixed E h) ≤ q)

include ord laws geo rank

theorem first : Finite (F q d.loc d.red 1) ∧ Nat.card (F q d.loc d.red 1) < q^3 := by
  obtain ⟨f,b⟩ := VariableOrbitRankSpecialize.bound E h hw ord i gen d laws geo
  exact ⟨f,(b.trans (Nat.pow_le_pow_left rank 2)).trans_lt
    (Nat.pow_lt_pow_right hq.out.one_lt (by decide))⟩

include inj ker zero ann

theorem endpoint (m : ℕ) : Finite (W q d.loc ψ m) ∧ Nat.card (W q d.loc ψ m) < q^3 := by
  obtain ⟨f,b⟩ := VariableOrbitRankSpecialize.endpoint E h hw ord i gen d laws geo ψ
    inj ker zero ann m
  exact ⟨f,(b.trans (Nat.pow_le_pow_left rank 2)).trans_lt
    (Nat.pow_lt_pow_right hq.out.one_lt (by decide))⟩

#print axioms first
#print axioms endpoint

end
end Proofs.Beal.VariableOrbitRankObstruction
