module

public import Proofs.Beal.VariableOrbitRoomCubicLabelsLift
import Mathlib.Tactic

/-! # Cancellation in the integers and the common scalar in the residue field -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicMoments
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


open VariableOrbitRoomCubicLabelsLift (labels scaled)
variable [IsCMField B] {u : Fin 4 → B} (r : Fin 8)
local notation "θ" => IsCMField.complexConj B
local notation "A₁" => abscissa v u
local notation "B₁" => ord g a b v r
local notation "Y₀" => ref g F
local notation "Z₁" => scale F

def coef {L : Type*} [Field L] (a b n : ℤ) (w : L) :=
  ((1-2*C w)*((n:L)/((a:L)-b)))^3*(6/64)

theorem moments (big : 32<p) (large : 7≤q) (hg : 2*g+1=q) (hm : 1 ≤ m)
    (div : a+b=(q:ℤ)^(m+1)*n) (nd : (a:K)-b≠0) (ns : 2*F₁-1≠0)
    (packet : Packet g q a b v r u) :
    ∃ (D : W q K) (U : Fin 4 → W q K), ι D=φ Z₁ ∧ π D=scale F₁ ∧
      (∀ e, Near π ι q m D (φ Y₀) (φ (A₁ e)) (φ (B₁ e)) (φ (θ (A₁ e))) (φ (θ (B₁ e))) (U e)) ∧
      U 0+U 1-U 2-U 3=0 ∧
      π (U 0)^3+π (U 1)^3-π (U 2)^3-π (U 3)^3=coef a b n z₀*cubic (L₁ (z₀^2)) r := by
  obtain ⟨D,hd,rd⟩ := scaled E h hv hw big
  have hz := primitive h hw
  have all (e : Fin 4) : ∃ U : W q K,
      ι U = φ ((1-2*F)*((n:B)/D₀*V r e v)) ∧
      π U = (1-2*F₁)*((n:K)/((a:K)-b)*V r e z₀) ∧
      Near π ι q m D (φ Y₀) (φ (A₁ e)) (φ (B₁ e)) (φ (θ (A₁ e))) (φ (θ (B₁ e))) U := by
    obtain ⟨hx,hj,hk,hl⟩ := labels E h hv hw r e
    exact VariableOrbitRoomCubicDisk.disk E h hv hw (by omega) div nd hx hj hk hl
      (VariableOrbitRoomCubicDistinct.labels hz big r e) (common hv big r e).symm
      (common hz big r e).symm ns (VariableOrbitRoomCubicDistinct.labels hv big r e)
      (packet.live e) (packet.power e) hg large hm hd
  choose U hu ru near using all
  refine ⟨D,U,hd,rd,near,?_,?_⟩
  · apply incl_injective q K
    rw [map_sub,map_sub,map_add,map_zero,hu,hu,hu,hu,←map_add,←map_sub,←map_sub,←map_zero φ]
    apply congrArg φ
    linear_combination ((1-2*F)*((n:B)/D₀))*
      (VariableOrbitRoomCubicCancel.linear (hv.ne_zero hp.out.ne_zero) (by norm_num) r)
  · rw [ru,ru,ru,ru,coef]
    linear_combination ((1-2*F₁)*((n:K)/((a:K)-b)))^3*
      (VariableOrbitRoomCubicCancel.third (hz.ne_zero hp.out.ne_zero) (VariableCusp.residue_two_ne hg) r)

#print axioms moments

end
end Proofs.Beal.VariableOrbitRoomCubicMoments
