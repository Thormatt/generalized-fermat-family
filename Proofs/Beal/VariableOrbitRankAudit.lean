module

public import Proofs.Beal.VariableOrbitRankCharts
public import Proofs.Beal.VariableOrbitRankTransfer
public import Proofs.Beal.VariableOrbitRankRationalWitt
public import Proofs.Beal.VariableOrbitRankCross
public import Proofs.Beal.VariableOrbitRankProduct
public import Proofs.Beal.VariableOrbitRankPoint
import Mathlib.Tactic

/-! # The fixed-field q-torsion bound and the four configurations in a single criterion -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankAudit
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


open VariableOrbitRankSubfield (θ₀)
open VariableOrbitRankCharts (Inputs)
open VariableOrbitJacobiLinear (Certificate)
local notation "F₀" => VariableOrbitRankSubfield.F E h

/-- Number of inverted q-torsion classes in the field fixed by the tame involution. -/
def count : ℕ :=
  Nat.card {y : ClassGroup (𝓞 F₀) // y^q=1 ∧ action F₀ (θ₀ E h) y=y⁻¹}

theorem transfer : Nat.card (mixed E h) ≤ count E h :=
  VariableOrbitRankTransfer.card E h

include ord laws geo

theorem first :
    Finite (F q d.loc d.red 1) ∧ Nat.card (F q d.loc d.red 1) ≤ (count E h)^2 := by
  obtain ⟨f,t⟩ := VariableOrbitRankSpecialize.bound E h hw ord i gen d laws geo
  exact ⟨f,t.trans (Nat.pow_le_pow_left (transfer E h) 2)⟩

include inj ker zero ann

theorem audit :
    (Finite (F q d.loc d.red 1) ∧ Nat.card (F q d.loc d.red 1) ≤ (count E h)^2) ∧
    (∀ m : ℕ, Finite (W q d.loc ψ m) ∧ Nat.card (W q d.loc ψ m) ≤ (count E h)^2) ∧
    (32<p → 2<q → ∀ {l : ℕ → ℕ}, Certificate q (-1:(ZMod p)ˣ) l →
      Odd (orderOf (q:ZMod p)) → 2*orderOf (q:ZMod p) = p-1 →
      Inputs (p:=p) (q:=q) w d.loc ψ → q < count E h) := by
  refine ⟨first E h hw ord i gen d laws geo,?_,?_⟩
  · intro m
    obtain ⟨f,t⟩ := VariableOrbitRankSpecialize.endpoint E h hw ord i gen d laws geo ψ
      inj ker zero ann m
    exact ⟨f,t.trans (Nat.pow_le_pow_left (transfer E h) 2)⟩
  intro big large l base degree size inputs
  exact lt_of_not_ge fun le => VariableOrbitRankCharts.obstruction E h hw ord i gen d laws geo
    ψ inj ker zero ann ((transfer E h).trans le) big large base degree size inputs

#print axioms transfer
#print axioms first
#print axioms audit

end
end Proofs.Beal.VariableOrbitRankAudit
