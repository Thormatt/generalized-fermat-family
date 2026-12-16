module

public import Proofs.Beal.VariableOrbitRayCurve
public import Proofs.Beal.VariableOrbitShiftWitt
import Mathlib.Tactic

/-! # The fixed reference class on the axis -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftReference
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableWitt VariableAmbient VariableDescent VariableLocalization
open VariableRealFactor VariableSubstitution VariableCusp VariableCover VariableCharacter
open VariableAwayAssembly (f real real_compat embed f_embed integers)
open VariableAwayJointDisk (curve beta beta_square scalar)
open VariableSplitWitt (disk TestAt origin)
open VariableSplitWittDisk
open VariableOrbitProjectAxisNormalize (t)
open VariableOrbitRayOrbitSum (phase)
set_option maxHeartbeats 1150000
set_option maxRecDepth 9500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
  [IsCMField B] {v : B}
variable (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (odd : Odd q)
variable {a b : ℤ} {m : ℕ} {j : ZMod p} {y : B}

local notation "δ" => (2-(v+v⁻¹))
local notation "ε" => Branch.axis
local notation "d₀" => curve E h hv ε
local notation "ι" => algebraMap (VariableAwayFields.k E h) E
local notation "φ" => embed E h hv
local notation "A₀" => real E h hv (D hv)
local notation "B₀" => real E h hv (Branch.axis.scale p q (D hv))
local notation "τ" => VariableAwayFields.j E h
local notation "k₀" => VariableAwayFields.k E h
local notation "θ" => Branch.axis.scale p q δ

variable {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
local notation "σ₀" => VariableOrbitRayTame.gal h E gen
local notation "δ₀" => VariableOrbitRayTame.delta h E gen
local notation "sd" => VariableOrbitRayCurve.sd E h hv ε gen

theorem x : ι A₀=φ δ := by rw [real_compat,map_D]

theorem y_image : ι B₀=φ θ := by
  rw [real_compat,Branch.scale,map_div₀,map_pow,map_ofNat,map_D]
  rfl

include odd in
theorem center : A₀^q=B₀^2-d₀ := by
  have hh := axis_reference odd (D_ne_zero hv) (one_pow 2)
  rw [one_mul] at hh
  unfold VariableAwayJointDisk.curve
  change (real E h hv (D hv))^q = (real E h hv ((D hv)^((q-1)/2+1)/2))^2 -
    real E h hv (VariableSubstitution.constant (D hv) ((D hv)^((q-1)/2+1)/2))
  rw [←map_pow (real E h hv) _ 2,hh,map_add,map_pow,add_sub_cancel_right]

variable [IsDedekindDomain (Cover q (curve E h hv .axis))]
def base : ClassGroup (Cover q d₀) := pointIdealClass (q:=q) (d:=d₀) A₀ B₀ (center E h hv odd)

theorem fixed : classMap q δ₀ sd (base E h hv odd) = base E h hv odd :=
  point_class_map q δ₀ sd _ _ (center E h hv odd) _ _ (center E h hv odd)
    (VariableOrbitRayCurve.tame_real E h hv gen _) (VariableOrbitRayCurve.tame_real E h hv gen _)

#print axioms center
#print axioms fixed

end
end Proofs.Beal.VariableOrbitShiftReference
