module

public import Proofs.Beal.VariableOrbitShiftReference
public import Proofs.Beal.VariableOrbitShiftMap
public import Proofs.Beal.VariableOrbitShiftPoints
import Mathlib.Tactic

/-! # The shifted graph relative to its center is fixed under the tame action -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftFixed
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
set_option maxHeartbeats 4400000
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

open VariableOrbitShiftConjugate (pair)
open VariableOrbitShiftReference (base)
open VariableOrbitShiftPoints (ord)
open VariableOrbitRayCurve (tame_embed)
variable [IsDedekindDomain (Cover q (curve E h hv .axis))]

def difference (a b : ℤ) (j : ZMod p) (y : B) :=
  pair E h d₀ (φ (δ*y)) (φ (ord q a b v j)) / (base E h hv odd)^2

theorem graph (x y : B) :
    classMap q δ₀ sd (pair E h d₀ (φ x) (φ y))=pair E h d₀ (φ x) (φ y) := by
  apply VariableOrbitShiftConjugate.fixed E h d₀ (φ x) (φ y) δ₀ sd
    (VariableOrbitRayTame.gal h E gen).toRingEquiv.toRingHom
    (fun _ => rfl) (tame_embed E h hv gen x) (tame_embed E h hv gen y)
  · rw [VariableAwayFields.restrict E h φ]
    exact tame_embed E h hv gen _
  · rw [VariableAwayFields.restrict E h φ]
    exact tame_embed E h hv gen _

theorem fixed (a b : ℤ) (j : ZMod p) (y : B) :
    classMap q δ₀ sd (difference E h hv odd a b j y)=difference E h hv odd a b j y := by
  rw [difference,map_div,map_pow,graph,VariableOrbitShiftReference.fixed]

#print axioms graph
#print axioms fixed

end
end Proofs.Beal.VariableOrbitShiftFixed
