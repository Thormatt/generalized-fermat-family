module

public import Proofs.Beal.VariableOrbitShiftCommon
public import Proofs.Beal.VariableOrbitRayTraceApplication
import Mathlib.Tactic

/-! # Signed trace descent for the class of a shifted graph

This step only needs a tame-fixed class, together with the common
shift data at the enlarged local places.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftApplication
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
variable {M : Type} [Field M] [Finite M] [CharP M q] (i : K →+* M)
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "U" => (ZMod p)ˣ
local notation "br" => Branch.axis
local notation "wd" => fun d : U => phase w (d:P)
local notation "hd" => fun d : U => primitive hw (Units.ne_zero d)
local notation "hi" => fun d : U => IsPrimitiveRoot.map_of_injective
  (primitive hw (Units.ne_zero d)) (RingHom.injective i)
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
local notation "loc" => fun d : U => f E h ((hi) d)
local notation "base" => fun d : U => baseMap E h ((hi) d)
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

theorem contradiction (X : ClassGroup (Cover q (curve E h hv br)))
    (fixed : classMap q δ₀ (sd E h hv br gen) X = X)
    (ord : orderOf (q:P)=Module.finrank Q K)
    (recip : Principal p (Module.finrank Q K) E)
    (fail : ¬ Relations (traced q w j))
    (visible : ∀ d : U, Shift h br odd ((hd) d))
    (tests : Tests E h hv br hw i gen m) (na : a ≠ 0)
    (localize : ∀ d : U, ∀ [IsDedekindDomain (Cover q (localCurve p q br (i ((wd) d))))],
      VariableOrbitShiftDiff.Pair h odd ((hd) d) i a m j
        (classMap q (baseMap E h ((hi) d)) (curve_map E h hv br odd ((hi) d)) X)) : False := by
  let e (d : U) := localCurve p q br (i ((wd) d))
  let B' (d : U) := localBeta h br odd ((hi) d)
  have hs (d : U) : B' d ^ 2=e d := localSquare h br odd ((hi) d)
  have ne (d : U) : B' d≠0 := localNe h br odd ((hi) d)
  have glob := VariableSplitAssembly.nonsquare E h hv br odd hw
  let _ : Fact (Irreducible (branchPoly (curve E h hv br))) :=
    ⟨irreducible_X_pow_sub_C_of_prime (by decide) glob⟩
  let _ : ∀ d, IsDedekindDomain (Cover q (e d)) :=
    fun d => cover_dedekind q (fun hz : e d=0 => pow_ne_zero 2 (ne d) ((hs d).trans hz))
  have pos (d : U) : loc d β₀=B' d := sign E h hv br odd ((hi) d)
  have nb : β₀≠0 := by
    intro z
    exact ne 1 ((pos 1).symm.trans (by rw [z,map_zero]))
  let V := Units.mk0 (((2*β₀)⁻¹)^2) (pow_ne_zero _ (inv_ne_zero (mul_ne_zero two_ne_zero nb)))
  obtain ⟨early,rest⟩ := tests V rfl
  obtain ⟨u,nu,A,hA⟩ := VariableOrbitShiftCommon.roots E h hv odd hw i X visible na localize
  let T₀ (d : U) := χ h br odd ((hi) d) (generator h br odd ((hi) d))
  have tv : T₀ = (fun d => powerMap q (loc d) (powerClass q V)) :=
    funext (fun d => VariableOrbitRayTraceBranch.branch E h hv br odd ((hd) d) i V rfl)
  rw [←tv] at early rest
  exact VariableOrbitRayTraceDescent.excluded i (small E h hw)
    (r E h) (VariableAwayFields.primitive E h) β₀ (beta_square E h hv br) σ₀ X
    m (degree_coprime E h odd) g gen δ₀ (sd E h hv br gen)
    (delta_r h gen E) rfl (tame_beta E h hv br gen)
    fixed
    e B' base (fun d => curve_map E h hv br odd ((hi) d)) loc (fun _ => rfl)
    hs ne pos (fun _ => VariableOrbitWittAction.power q M g (VariableOrbitRayTame.coprime gen))
    (fun d => VariableOrbitRayAction.local_fixed h br odd gen ((hi) d))
    (fun d => VariableOrbitRayAction.compat E h gen ((hi) d))
    A (fun d => (hA d).1) nb (θ).toRingHom (RingHom.ext (VariableAwayFields.fixed E h))
    (VariableAwayJointDisk.beta_neg E h hv br) (traced q w j) fail
    (fun d => VariableOrbitRayTraceBranch.compatible E h ((hd) d) i)
    u nu (fun d => (hA d).2)
    (fun _ live adm => VariableOrbitRayTraceBranch.weighted E h hv br hw i ord recip live adm)
    early (J:=fun _ _ => U) (fun _ _ d => d) rest

#print axioms contradiction

end
end Proofs.Beal.VariableOrbitShiftApplication
