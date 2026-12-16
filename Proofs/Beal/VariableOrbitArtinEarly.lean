module

public import Proofs.Beal.VariableOrbitArtinReflect
public import Proofs.Beal.VariableOrbitRayOneClass
import Mathlib.Tactic

/-! # No invisible tame weight one under the full Jacobi certificate -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitArtinEarly
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField IsDedekindDomain VariableCover VariableLocalization VariableAmbient
open VariableWitt VariableCusp VariableClassAction
open VariableExclusion (powerClass)
open VariableAwayFields (xi z xi_primitive z_primitive)
open VariableAwayAssembly (f_z f_xi)
open VariableAwayJointDisk (beta)
open VariableOrbitRayOrbitSum (primitive)
open VariableOrbitRayTame (gal)
open VariableOrbitRayTraceBranch (small)
open VariableOrbitMotionSign (rad)
open VariableOrbitRaySmallList (Invisible)
open scoped IsMulCommutative

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
variable {K : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
variable (h : VariableAwayFields.Range p q) (hw : IsPrimitiveRoot w p)
    (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
local notation "U" => (ZMod p)ˣ
local notation "sm" => small E h hw
local notation "PE" => HeightOneSpectrum (𝓞 E)
local notation "Cl" => ClassGroup (𝓞 E)
local notation "θ" => VariableAwayFields.j E h
set_option maxHeartbeats 4500000
set_option maxRecDepth 9000

variable [ho : Fact (Odd q)]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
    [IsCMField B] {v : B} (hv : IsPrimitiveRoot v p) (br : Branch)
    {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    (recip : VariableOrbitRayReciprocity.Principal)
    (detect : VariableOrbitArtinDetect.Detect)
local notation "σ₀" => AlgEquiv.toRingEquiv (gal h E gen)
include ord recip detect

open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitRaySmallTests (Early)

theorem early {W : ℕ → ℕ} (test : Certificate q (-1:U) W) :
    Early E h hv br hw gen := by
  rw [VariableOrbitRaySmallList.first]
  intro c bad
  obtain ⟨G,group,χ,⟨C,nz⟩,exponent,sign,eig⟩ :=
    VariableOrbitArtinReflect.character E h hw ord hv br gen recip detect hq.out.pos bad
  have mod : g^(q-1) ≡ 1 [MOD q] := by
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,gen.pow_eq_one]
  have fix (D : Cl) : χ (action E σ₀ D)=χ D := by
    rw [eig,pow_eq_pow_of_modEq mod (exponent D),pow_one]
  exact nz (VariableOrbitRayOneClass.of_inverse E h hv gen test χ exponent fix sign C)

#print axioms early

end
end Proofs.Beal.VariableOrbitArtinEarly
