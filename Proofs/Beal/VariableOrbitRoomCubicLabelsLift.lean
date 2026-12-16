module

public import Proofs.Beal.VariableOrbitRoomCubicDisk
public import Proofs.Beal.VariableOrbitRoomCubicPacket
public import Proofs.Beal.VariableOrbitRoomCubicDegree
public import Proofs.Beal.VariableOrbitRoomCubicCancel
import Mathlib.Tactic

/-! # Reduction of the oriented labels including negative powers -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicLabelsLift
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableWitt
open VariableAmbient hiding J
open VariableAwayAssembly (f embed f_embed)
open VariableOrbitRankInfinityReduction (Red UnitsLift)
open VariableOrbitRankInfinityDistinct (Labels)
open VariableOrbitRankInfinityPoint (scale beta ref ordinate)

open VariableOrbitRankInfinityResidue (tangent)
open VariableOrbitRankProduct (δ Y)
open VariableOrbitRankCross (cross)
open VariableOrbitRankInfinityFour (Point)
variable {p q m g : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] {v : B}
    {K : Type*} [Field K] [Finite K] [CharP K q] {w : K}
    (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (hw : IsPrimitiveRoot w p)
    {a b n : ℤ}
local notation "π" => ρ q K
local notation "ι" => incl q K
local notation "φ" => RingHom.comp (f E h hw) (embed E h hv)
local notation "D₀" => ((a:B)-b)
local notation "S₀" => ((a:B)+b)
local notation "Z₀" => VariableOrbitRankProduct.Z
set_option maxHeartbeats 3300000
set_option maxRecDepth 8500
open VariableOrbitRankInfinityWitt (units)
open VariableOrbitRankInfinitySign (map_scale map_delta map_R)
open VariableOrbitRoomCubicOrient (X J L V C)
open VariableOrbitRoomCubicPacket (abscissa ord Packet)
open VariableOrbitRoomCubicLabels (cubic)
open VariableOrbitRankInfinityWitt (root primitive)
open VariableOrbitRoomCubicDisk (Near)
open VariableOrbitRoomCubicCross (common)
local notation "K₁" => VariableOrbitRoomCubicOrient.K
local notation "L₁" => VariableOrbitRoomCubicLabels.L
local notation "z₀" => (w^q)
local notation "F" => C v
local notation "F₁" => C z₀


theorem power (n : ℤ) : Red π ι (φ (v^n)) (z₀^n) := by
  obtain ⟨k,rfl|rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast,zpow_natCast,map_pow];exact (root E h hv hw).pow k
  · rw [zpow_neg,zpow_neg,zpow_natCast,zpow_natCast,map_inv₀,map_pow]
    exact ((root E h hv hw).pow k).inv units (pow_ne_zero _ ((primitive h hw).ne_zero hp.out.ne_zero))

theorem labels (r : Fin 8) (e : Fin 4) :
    Red π ι (φ (X r e v)) (X r e z₀) ∧ Red π ι (φ (J r e v)) (J r e z₀) ∧
    Red π ι (φ (K₁ r e v)) (K₁ r e z₀) ∧ Red π ι (φ (L r e v)) (L r e z₀) :=
  ⟨power E h hv hw _,power E h hv hw _,power E h hv hw _,power E h hv hw _⟩

theorem scaled (big : 32<p) : Red π ι (φ (scale F)) (scale F₁) := by
  have z := primitive h hw
  rw [map_scale,VariableOrbitRoomCubicOrient.map_C]
  have t := VariableOrbitRoomCubicDegree.red units z big (root E h hv hw)
  obtain ⟨a,b⟩ := VariableOrbitRoomCubicPacket.good z big
  exact VariableOrbitRankInfinityResidue.scale_red units t a b

#print axioms power
#print axioms labels
#print axioms scaled

end
end Proofs.Beal.VariableOrbitRoomCubicLabelsLift
