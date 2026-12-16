module

public import Proofs.Beal.VariableOrbitShiftFixed
import Mathlib.Tactic

/-! # Identify the two conjugate quotients in every Witt embedding -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftImage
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

open VariableOrbitShiftPoints (ord)
open VariableOrbitShiftReference (base)
variable {M : Type*} [Field M] [Finite M] [CharP M q] {w : M} (hw : IsPrimitiveRoot w p)
local notation "F₀" => f E h hw
local notation "ψ" => baseMap E h hw
local notation "c₀" => localCurve p q ε w

theorem constant :
    ι d₀=φ (VariableSubstitution.constant δ θ) := by
  rw [VariableAwayJointDisk.curve,real_compat]
  apply congrArg (embed E h hv)
  unfold VariableSubstitution.constant VariableSubstitution.ratioSquared
  rw [map_mul,map_pow,map_div₀,map_sub,map_ofNat,map_D]
  rw [Branch.scale,map_div₀,map_pow,map_ofNat,map_D]
  rfl

include odd in
theorem local_point (eq : y^q=1-δ*t a b v j*(1-t a b v j)) :
    (F₀ (φ (δ*y)))^q=(F₀ (φ (ord q a b v j)))^2-c₀ := by
  have H := VariableOrbitShiftPoints.curve hv odd eq
  have eq₀ : F₀ (φ (VariableSubstitution.constant δ θ))=c₀ := by
    rw [←constant E h hv]
    exact curve_map E h hv .axis odd hw
  rw [←map_pow,←map_pow,H,map_sub φ,map_pow φ,map_sub F₀,map_pow F₀,eq₀]

include odd in
theorem local_center : (ψ A₀)^q=(ψ B₀)^2-c₀ := by
  rw [←map_pow,VariableOrbitShiftReference.center E h hv odd,map_sub,map_pow,
    curve_map E h hv .axis odd hw]

variable [IsDedekindDomain (Cover q (curve E h hv .axis))] [IsDedekindDomain (Cover q (localCurve p q .axis w))]
local notation "cm" => classMap q ψ (curve_map E h hv ε odd hw)

theorem image_center :
    cm (base E h hv odd) =
      pointIdealClass (ψ A₀) (ψ B₀) (local_center E h hv odd hw) :=
  point_class_map q ψ (curve_map E h hv .axis odd hw) _ _ (VariableOrbitShiftReference.center E h hv odd)
    _ _ (local_center E h hv odd hw) rfl rfl
open VariableOrbitShiftFixed (difference)
local notation "σ" => IsCMField.complexConj B

theorem image (cop : IsCoprime a b) (depth : (q:ℤ)^2 ∣ b) (nz : b≠0)
    (nj : j≠0) (eq : y^q=1-δ*t a b v j*(1-t a b v j)) :
    let ref := pointIdealClass (ψ A₀) (ψ B₀) (local_center E h hv odd hw)
    let R := pointIdealClass (F₀ (φ (δ*y))) (F₀ (φ (ord q a b v j))) (local_point E h hv odd hw eq)
    let R' := pointIdealClass (F₀ (φ (δ*σ y))) (F₀ (φ (ord q a b v (-j))))
      (local_point E h hv odd hw (VariableOrbitShiftPoints.paired hv eq))
    cm (difference E h hv odd a b j y) = (R/ref)*(R'/ref) := by
  intro ref R R'
  have ne := VariableOrbitShiftDistinct.distinct E h hv cop depth nz j nj eq
  have eX : τ (φ (δ*y))=φ (δ*σ y) := by
    rw [VariableAwayFields.restrict E h φ,map_mul σ,VariableOrbitShiftPoints.fixed hv]
  have eY : τ (φ (ord q a b v j))=φ (ord q a b v (-j)) := by
    rw [VariableAwayFields.restrict E h φ,VariableOrbitShiftPoints.negative hv]
  have cv' : (F₀ (τ (φ (δ*y))))^q=(F₀ (τ (φ (ord q a b v j))))^2-c₀ := by
    rw [eX,eY]
    exact local_point E h hv odd hw (VariableOrbitShiftPoints.paired hv eq)
  have pair := VariableOrbitShiftMap.image E h d₀ (φ (δ*y)) (φ (ord q a b v j)) ne F₀
    (curve_map E h hv .axis odd hw) (local_point E h hv odd hw eq) cv'
  have replace : pointIdealClass (F₀ (τ (φ (δ*y)))) (F₀ (τ (φ (ord q a b v j)))) cv' = R' := by
    dsimp only [R']
    congr 1 <;> first | rw [eX] | rw [eY]
  rw [replace] at pair
  unfold difference
  rw [map_div,map_pow,image_center]
  change cm _ / ref^2 = _
  change cm _ = R*R' at pair
  rw [pair,div_mul_div_comm,sq]

#print axioms local_point
#print axioms image_center
#print axioms image

end
end Proofs.Beal.VariableOrbitShiftImage
