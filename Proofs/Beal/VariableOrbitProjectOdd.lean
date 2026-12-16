module

public import Proofs.Beal.VariableOrbitProjectDual
public import Proofs.Beal.VariableOrbitProjectEven
import Mathlib.Tactic

/-! # Reflected obstruction for odd weights in the nonsplit residue field -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectOdd
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 6000

open NumberField IsDedekindDomain VariableCover VariableLocalization VariableCusp
open VariableExclusion (powerClass)
open VariableClassAction (action)
open VariableOrbitRayTame (gal)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [ho : Fact (Odd q)]
variable (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] [IsCMField B]
    {v : B} (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p)
    {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
local notation "θ" => VariableAwayFields.j E h
local notation "σ₀" => AlgEquiv.toRingEquiv (gal h E gen)
local notation "Cl" => ClassGroup (𝓞 E)
open VariableAmbient VariableWitt
variable {K : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    (hw : IsPrimitiveRoot w p) (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
    (recip : VariableOrbitRayReciprocity.Principal) (detect : VariableOrbitArtinDetect.Detect)
local notation "sm" => VariableOrbitRayTraceBranch.small E h hw
open VariableOrbitProjectZero (Virtual admissible)
open VariableOrbitCompositeKill (Table)
open VariableOrbitRaySmallList (Invisible)

include hv ord recip detect in
/-- Reflection has weight q-l. At l=1 this is the trivial tame
character, requiring the prime conductor descent instead of a table row. -/
theorem vanish (base : VariableQuotient.NoInvertedClasses q B) (table : Table h.ne.symm)
    {l : ℕ} (hi : l < q-1) (od : Odd l) {c : PowerClasses q E}
    (virt : Virtual q c) (sign : powerMap q (θ).toRingHom c = c⁻¹)
    (eig : powerMap q (σ₀).toRingHom c = c^(g^l:ℕ))
    (locs : ∀ d, powerMap q (sm d) c = 1) : c = 1 := by
  by_contra nz
  have bad : Invisible E h hv .unramified hw gen l c :=
    ⟨admissible virt sign _,nz,locs,eig⟩
  by_cases h1 : l = 1
  · subst l
    obtain ⟨G,group,χ,⟨C,live⟩,kill,inv,act⟩ :=
      VariableOrbitArtinReflect.character E h hw ord hv .unramified gen recip detect
        hq.out.pos bad
    have mod : g^(q-1) ≡ 1 [MOD q] := by
      rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,gen.pow_eq_one]
    have fix (x : Cl) : χ (action E σ₀ x) = χ x := by
      rw [act,pow_eq_pow_of_modEq mod (kill x),pow_one]
    exact live (VariableOrbitProjectDual.trivial E h hv gen base χ kill fix inv C)
  obtain ⟨y,eq⟩ := od
  have even : Even (q-l) := by
    obtain ⟨x,hx⟩ := ho.out
    exact ⟨x-y,by omega⟩
  obtain ⟨W,test⟩ := table (q-l) (by omega) (by omega) even
  exact VariableOrbitCompositeKill.reflected E h hw ord hv .unramified gen recip detect
    (by omega) test bad

#print axioms vanish

end
end Proofs.Beal.VariableOrbitProjectOdd
