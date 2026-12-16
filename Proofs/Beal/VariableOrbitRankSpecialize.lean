module

public import Proofs.Beal.VariableOrbitRankCyclotomic
public import Proofs.Beal.VariableOrbitRankHalfPower
import Mathlib.Tactic

/-! # Class group bound for all endpoint depths in the cyclotomic tower -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankSpecialize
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

structure Geometry : Prop where
  t : d.T = powerMap q (σ₀).toRingHom
  r : d.R = localMap E h hw i
  fixed : ∀ x, d.σ (d.inc x)=d.inc x
  zero : ∀ x, d.χ (d.inc x)=1
  rotate : ∀ z, d.χ (d.ρ z)=d.χ z
  tame : ∀ z, d.χ (d.σ z)=d.T (d.χ z)
  cross : ∀ z, d.σ (d.ρ z)=d.ρ^[g] (d.σ z)
  inject : Function.Injective (D d.ρ)
  commute : ∀ z, d.ι (D d.ρ z)=d.δ (d.ι z)
  local_inj : Function.Injective d.δ
  image : ∀ y, ∃ t, d.δ^[q-1] t=y^q
  line : ∀ z w, d.ι z=d.δ w → d.R (d.T (d.χ z))=d.R (d.χ z)
  signed : ∀ z, Virtual q (d.χ z) ∧ powerMap q (θ).toRingHom (d.χ z)=(d.χ z)⁻¹
  divide : Division d q

omit [Algebra (ZMod q) K] in
theorem compatible (a : Geometry E h hw i gen d) :
    d.Compatible q g τ₀ (group E h hw i) := by
  refine ⟨gen.eq_orderOf.symm,VariableOrbitRayTame.coprime gen,VariableKernel.classes_exponent,
    a.fixed,a.zero,a.rotate,a.tame,a.cross,a.inject,a.commute,a.local_inj,a.image,a.line,?_,?_⟩
  · intro z v
    rw [a.r] at v
    exact (VariableOrbitRankRadical.mem E h hw i _).mpr ⟨a.signed z,v⟩
  rw [a.t]
  exact VariableOrbitRankHalfPower.exists_power E h gen

include ord

theorem bound (laws : Laws) (a : Geometry E h hw i gen d) :
    Finite (F q d.loc d.red 1) ∧ Nat.card (F q d.loc d.red 1) ≤ Nat.card (mixed E h)^2 := by
  obtain ⟨fin,m⟩ := VariableOrbitRankCyclotomic.bound E h hw ord i laws
  obtain ⟨f,c⟩ := VariableOrbitRankGlobal.bound d (compatible E h hw i gen d a) a.divide fin
  exact ⟨f,c.trans m⟩

theorem endpoint (laws : Laws) (a : Geometry E h hw i gen d) (ψ : L →* A)
    (inj : Function.Injective (fun y : L => y^q))
    (ker : ∀ x, d.red x=1 → ∃ z, x=z^q)
    (zero : ∀ x, ψ (d.loc x)=1) (ann : ∀ y, ψ y ^ q=1) (m : ℕ) :
    Finite (W q d.loc ψ m) ∧ Nat.card (W q d.loc ψ m) ≤ Nat.card (mixed E h)^2 := by
  obtain ⟨fin,t⟩ := VariableOrbitRankCyclotomic.bound E h hw ord i laws
  obtain ⟨f,c⟩ := VariableOrbitRankGlobal.endpoint d (compatible E h hw i gen d a)
    a.divide fin ψ inj ker zero ann m
  exact ⟨f,c.trans t⟩

#print axioms compatible
#print axioms bound
#print axioms endpoint

end
end Proofs.Beal.VariableOrbitRankSpecialize
