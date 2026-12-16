module

public import Proofs.Beal.VariableOrbitShiftApplication
public import Proofs.Beal.VariableOrbitRayTraceSolves
import Mathlib.Tactic

/-! # Choosing the enlarged residue field for a shifted pair

The same arithmetic inputs used for the axis curve suffice at every
positive depth. The global class and the common multiplier are fixed
before the local solution field is chosen.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftSolves
open NumberField VariableWitt VariableAmbient VariableLocalization
open VariableCusp VariableCover VariableCharacter
open VariableAwayJointDisk (curve beta beta_square)
open VariableSplitWitt (Shift)
open VariableSplitWittDisk
open VariableOrbitRayOrbitSum (phase primitive)
open VariableOrbitShiftTangent (traced)
open VariableSplitAssembly (generator)
open VariableOrbitRayObstruction (Relations)
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 7500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
variable {K : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
  [IsCMField B] {v : B}
variable (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p)
    (odd : Odd q) (hw : IsPrimitiveRoot w p)
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "U" => (ZMod p)ˣ
local notation "br" => Branch.axis
local notation "wd" => fun d : U => phase w (d:P)
local notation "hd" => fun d : U => primitive hw (Units.ne_zero d)
variable [Fact (Odd q)] [IsDedekindDomain (Cover q (curve E h hv Branch.axis))]
variable {a : ZMod q} {m : ℕ} {j : ZMod p}

open VariableAwayAssembly (f)
open VariableOrbitRayTame (gal delta delta_r)
open VariableOrbitRayCurve (sd tame_beta)
open VariableOrbitRayTraceBranch (small)
open VariableOrbitRayTraceRow (Principal)
open VariableAwayFields (degree_coprime r)
open VariableExclusion (powerClass)
open VariableOrbitRayTraceApplication (Tests)
variable {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
local notation "θ" => VariableAwayFields.j E h
local notation "β₀" => beta E h hv br
local notation "σ₀" => RingEquiv.toRingHom (AlgEquiv.toRingEquiv (gal h E gen))
local notation "δ₀" => delta h E gen
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

theorem contradiction (X : ClassGroup (Cover q (curve E h hv br)))
    (fixed : classMap q δ₀ (sd E h hv br gen) X = X)
    (ord : orderOf (q:P)=Module.finrank Q K)
    (recip : Principal p (Module.finrank Q K) E)
    (fail : ¬ Relations (traced q w j))
    (visible : ∀ d : U, Shift h br odd ((hd) d))
    (inputs : VariableOrbitRayTraceSolves.Inputs E h hv br hw gen) (na : a ≠ 0)
    (localize : ∀ (M : Type) [Field M] [Finite M] [CharP M q] (i : K →+* M),
      VariableSplitSamples.Solves q i → ∀ d : U,
        ∀ [IsDedekindDomain (Cover q (localCurve p q br (i ((wd) d))))],
        let hi := ((hd) d).map_of_injective i.injective
        VariableOrbitShiftDiff.Pair h odd ((hd) d) i a m j
          (classMap q (baseMap E h hi) (curve_map E h hv br odd hi) X)) : False := by
  obtain ⟨M,_,_,_,i,solves,tests⟩ := inputs
  exact VariableOrbitShiftApplication.contradiction E h hv odd hw i gen X fixed ord
    recip fail visible (VariableOrbitRayTraceSolves.sufficient E h hv br hw i gen tests m)
    na (localize M i solves)

#print axioms contradiction

end
end Proofs.Beal.VariableOrbitShiftSolves
