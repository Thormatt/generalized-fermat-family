module

public import Proofs.Beal.VariableOrbitShiftImage
public import Proofs.Beal.VariableOrbitProjectCover
public import Proofs.Beal.VariableOrbitRaySigned
import Mathlib.Tactic

/-! # The conjugate shifted classes on a single axis curve -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankShiftPoints
noncomputable section
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 9400

open NumberField VariableCover VariableLocalization VariableAmbient VariableWitt
open VariableCusp VariableCharacter VariableSplitWittDisk
open VariableOrbitProjectAxisNormalize (t)
open VariableOrbitShiftPoints (ord paired)
open VariableAwayJointDisk (beta beta_square beta_neg)
open VariableOrbitRayCurve (tame_beta tame_embed)
open VariableAwayAssembly (embed)
open VariableOrbitRayTame (gal)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] [IsCMField B]
    {v : B} (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p)
    (odd : Odd q) {a b : ℤ} {j : ZMod p} {y : B}

local notation "δ" => (2-(v+v⁻¹))
local notation "β₀" => beta E h hv Branch.axis
local notation "φ" => embed E h hv
local notation "θ" => Branch.axis.scale p q δ
local notation "τ" => RingEquiv.toRingHom (VariableAwayFields.j E h)
local notation "σ" => IsCMField.complexConj B

include odd

theorem shifted (eq : y^q=1-δ*t a b v j*(1-t a b v j)) :
    (φ (δ*y))^q=(φ (ord q a b v j))^2-β₀^2 := by
  rw [←map_pow,VariableOrbitShiftPoints.curve hv odd eq,map_sub,map_pow,
    beta_square,VariableOrbitShiftImage.constant]

theorem center : (φ δ)^q=(φ θ)^2-β₀^2 := by
  rw [←VariableOrbitShiftReference.x E h hv,←VariableOrbitShiftReference.y_image E h hv,
    ←map_pow,VariableOrbitShiftReference.center E h hv odd,map_sub,map_pow,beta_square]

variable [IsDedekindDomain (Cover q (beta E h hv Branch.axis ^ 2))]
local notation "A" => ClassGroup (Cover q (β₀^2))

def piece (eq : y^q=1-δ*t a b v j*(1-t a b v j)) : A :=
  pointIdealClass _ _ (shifted E h hv odd eq) / pointIdealClass _ _ (center E h hv odd)

def pair (eq : y^q=1-δ*t a b v j*(1-t a b v j)) : A :=
  piece E h hv odd eq * piece E h hv odd (paired hv eq)

theorem mirror (sd : τ (β₀^2)=β₀^2) (eq : y^q=1-δ*t a b v j*(1-t a b v j)) :
    classMap q τ sd (piece E h hv odd eq)=piece E h hv odd (paired hv eq) := by
  unfold piece
  rw [map_div]
  refine congrArg₂ (· / ·)
    (point_class_map q τ sd _ _ (shifted E h hv odd eq) _ _
      (shifted E h hv odd (paired hv eq)) ?_ ?_)
    (point_class_map q τ sd _ _ (center E h hv odd) _ _ (center E h hv odd) ?_ ?_)
  · change VariableAwayFields.j E h _ = _
    rw [VariableAwayFields.restrict E h φ,map_mul σ,VariableOrbitShiftPoints.fixed hv]
  · change VariableAwayFields.j E h _ = _
    rw [VariableAwayFields.restrict E h φ,VariableOrbitShiftPoints.negative hv]
  · exact (VariableAwayFields.restrict E h φ _).trans
      (congrArg φ (VariableOrbitShiftPoints.fixed hv))
  · rw [←VariableOrbitShiftReference.y_image E h hv]
    exact VariableAwayFields.fixed E h _

theorem positive (sd : τ (β₀^2)=β₀^2) (eq : y^q=1-δ*t a b v j*(1-t a b v j)) :
    classMap q τ sd (pair E h hv odd eq)=pair E h hv odd eq := by
  have inv : ∀ x : A, (classMap q τ sd)^[2] x=x :=
    VariableOrbitProjectCover.periodic τ sd (VariableOrbitRaySigned.involutive E h)
  unfold pair
  rw [←mirror E h hv odd sd eq,map_mul]
  exact (congrArg (_ * ·) (inv (piece E h hv odd eq))).trans (mul_comm ..)

variable {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
local notation "s" => RingEquiv.toRingHom (AlgEquiv.toRingEquiv (gal h E gen))

theorem tame (sd : s (β₀^2)=β₀^2) (eq : y^q=1-δ*t a b v j*(1-t a b v j)) :
    classMap q s sd (piece E h hv odd eq)=piece E h hv odd eq := by
  unfold piece
  rw [map_div]
  exact congrArg₂ (· / ·)
    (point_class_map q s sd _ _ (shifted E h hv odd eq) _ _ (shifted E h hv odd eq)
      (tame_embed E h hv gen _) (tame_embed E h hv gen _))
    (point_class_map q s sd _ _ (center E h hv odd) _ _ (center E h hv odd)
      (tame_embed E h hv gen _) (tame_embed E h hv gen _))

theorem fixed (sd : s (β₀^2)=β₀^2) (eq : y^q=1-δ*t a b v j*(1-t a b v j)) :
    classMap q s sd (pair E h hv odd eq)=pair E h hv odd eq := by
  rw [pair,map_mul,tame E h hv odd gen sd,tame E h hv odd gen sd]

#print axioms shifted
#print axioms center
#print axioms positive
#print axioms fixed

end
end Proofs.Beal.VariableOrbitRankShiftPoints
