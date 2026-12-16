module

public import Proofs.Beal.VariableOrbitRayTraceDescent
public import Proofs.Beal.VariableOrbitRayTraceCommon
public import Proofs.Beal.VariableOrbitRayApplication
import Mathlib.Tactic

/-! # From actual branch points to the nonsplit tame descent -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayTraceApplication
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableWitt VariableAmbient VariableDescent VariableLocalization
open VariableRealFactor VariableSubstitution VariableCusp VariableCover VariableCharacter
open VariableAwayAssembly (f real real_compat embed f_embed integers)
open VariableAwayJointDisk (curve beta beta_square scalar)
open VariableSplitWitt (disk TestAt origin)
open VariableSplitWittDisk
set_option maxHeartbeats 2800000
set_option maxRecDepth 7500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
variable {K : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
  [IsCMField B] {v : B}
variable (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (br : Branch)
    (odd : Odd q) (hw : IsPrimitiveRoot w p)


open VariableAwayFields (product_primitive z xi z_primitive xi_primitive)
open VariableAwayAssembly (f_z f_xi)
open VariableExclusion (powerClass)
open IsDedekindDomain
open VariableSplitTameCriterion (Admissible)
local notation "θ" => VariableAwayFields.j E h
local notation "β₀" => beta E h hv br
open VariableOrbitRayOrbitSum (phase primitive)
open VariableOrbitRayTraceRow (Principal)
open VariableOrbitRayTraceModel (Weighted)
local notation "U" => (ZMod p)ˣ
variable {M : Type} [Field M] [Finite M] [CharP M q] (i : K →+* M)
open VariableSplitWitt (Shift)
open VariableSplitAssembly (generator reads)
open VariableOrbitRayAxis (ray)
local notation "wd" => fun d : U => phase w (d:ZMod p)
local notation "hd" => fun d : U => primitive hw (Units.ne_zero d)
local notation "hi" => fun d : U => IsPrimitiveRoot.map_of_injective (primitive hw (Units.ne_zero d)) (RingHom.injective i)
variable [Fact (Odd q)] {a b : ℤ} {P P₀ : Option (F B × F B)}

open VariableOrbitRayTame (gal delta delta_r)
open VariableOrbitRayCurve (sd tame_beta)
open VariableOrbitRayTraceBranch (small)
open VariableAwayFields (degree_coprime r)
open VariableOrbitRayKernel (Line)
open VariableSplitTameArithmetic (Blocked)
variable {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
local notation "σ₀" => RingEquiv.toRingHom (AlgEquiv.toRingEquiv (gal h E gen))
local notation "δ₀" => delta h E gen
local notation "k₀" => VariableAwayFields.k E h
local notation "ι₀" => algebraMap (VariableAwayFields.k E h) E
local notation "loc" => fun d : U => f E h ((hi) d)
local notation "base" => fun d : U => baseMap E h ((hi) d)
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

/-- Arithmetic conditions over fields only. There are no curve classes in these tests. -/
def Tests (m : ℕ) : Prop :=
  ∀ V : Eˣ, (V:E)=((2*β₀)⁻¹)^2 →
  let line := Line (H:=fun _ : U => PowerClasses q (T q M)) (powerMap q σ₀)
    (Admissible q β₀ (θ).toRingHom) (fun d => powerMap q (loc d))
    (fun d => powerMap q (loc d) (powerClass q V)) q g
  (1<m → ∀ c, line 1 c → ∃ d, powerMap q (small E h hw d) c≠1) ∧
  ∀ l c, l≠1 → line l c →
    Blocked (k:=k₀) (K:=fun _ : U => T q M) q β₀ base c

theorem contradiction (solves : VariableSplitSamples.Solves q i)
    (global : Global hv q a b br P P₀) (ord : orderOf (q:ZMod p)=Module.finrank (ZMod q) K)
    (recip : Principal p (Module.finrank (ZMod q) K) E)
    (fail : ¬ VariableOrbitRayObstruction.Relations (p:=p) (VariableOrbitRayTraceScale.profile q br w))
    (visible : ∀ d : U, Shift h br odd ((hd) d))
    (tests : Tests E h hv br hw i gen (br.depth q a b)) : False := by
  let e (d : U) := localCurve p q br (i ((wd) d))
  let B' (d : U) := localBeta h br odd ((hi) d)
  have hs (d : U) : B' d ^ 2=e d := localSquare h br odd ((hi) d)
  have ne (d : U) : B' d≠0 := localNe h br odd ((hi) d)
  have glob := VariableSplitAssembly.nonsquare E h hv br odd hw
  let _ : Fact (Irreducible (branchPoly (curve E h hv br))) :=
    ⟨irreducible_X_pow_sub_C_of_prime (by decide) glob⟩
  let _ : IsDedekindDomain (Cover q (curve E h hv br)) :=
    cover_dedekind q (fun hz : curve E h hv br=0 => glob 0 (by rw [hz]; simp))
  let _ : ∀ d, IsDedekindDomain (Cover q (e d)) :=
    fun d => cover_dedekind q (fun hz : e d=0 => pow_ne_zero 2 (ne d) ((hs d).trans hz))
  have pos (d : U) : loc d β₀=B' d := sign E h hv br odd ((hi) d)
  have nb : β₀≠0 := by
    intro z
    exact ne 1 ((pos 1).symm.trans (by rw [z,map_zero]))
  let V := Units.mk0 (((2*β₀)⁻¹)^2) (pow_ne_zero _ (inv_ne_zero (mul_ne_zero two_ne_zero nb)))
  obtain ⟨early,rest⟩ := tests V rfl
  obtain ⟨u,nu,A,hA⟩ := VariableOrbitRayTraceCommon.roots E h hv br odd hw i solves global visible
  let X := globalPointClass (real E h hv) (global.onCurve odd).1 /
    globalPointClass (real E h hv) (global.onCurve odd).2
  let T₀ (d : U) := χ h br odd ((hi) d) (generator h br odd ((hi) d))
  have tv : T₀ = (fun d => powerMap q (loc d) (powerClass q V)) :=
    funext (fun d => VariableOrbitRayTraceBranch.branch E h hv br odd ((hd) d) i V rfl)
  rw [←tv] at early rest
  exact VariableOrbitRayTraceDescent.excluded i (small E h hw)
    (r E h) (VariableAwayFields.primitive E h) β₀ (beta_square E h hv br) σ₀ X
    (br.depth q a b) (degree_coprime E h odd) g gen δ₀ (sd E h hv br gen)
    (delta_r h gen E) rfl (tame_beta E h hv br gen)
    (VariableOrbitRayCurve.fixed E h hv br odd gen global)
    e B' base (fun d => curve_map E h hv br odd ((hi) d)) loc (fun _ => rfl)
    hs ne pos (fun _ => VariableOrbitWittAction.power q M g (VariableOrbitRayTame.coprime gen))
    (fun d => VariableOrbitRayAction.local_fixed h br odd gen ((hi) d))
    (fun d => VariableOrbitRayAction.compat E h gen ((hi) d))
    A (fun d => (hA d).1) nb (θ).toRingHom (RingHom.ext (VariableAwayFields.fixed E h))
    (VariableAwayJointDisk.beta_neg E h hv br) (VariableOrbitRayTraceScale.profile q br w) fail
    (fun d => VariableOrbitRayTraceBranch.compatible E h ((hd) d) i)
    u nu (fun d => (hA d).2)
    (fun _ live adm => VariableOrbitRayTraceBranch.weighted E h hv br hw i ord recip live adm)
    early (J:=fun _ _ => U) (fun _ _ d => d) rest

#print axioms Tests
#print axioms contradiction

end
end Proofs.Beal.VariableOrbitRayTraceApplication
