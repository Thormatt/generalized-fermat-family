module

public import Proofs.Beal.VariableOrbitShiftLift
public import Proofs.Beal.VariableOrbitShiftMoments
public import Proofs.Beal.VariableOrbitRayWildWitt
import Mathlib.Tactic

/-! # The exact residue of a shifted axis lift -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftChart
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
variable (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
  [IsCMField B] {v : B}
variable (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (odd : Odd q)
variable {a b D : ℤ} {m : ℕ} {j : ZMod p} {y : B}

local notation "δ" => (2-(v+v⁻¹))
local notation "ε" => Branch.axis
local notation "d₀" => curve E h hv ε
local notation "ι" => algebraMap (VariableAwayFields.k E h) E
local notation "φ" => embed E h hv

variable {L : Type*} [Field L] [Finite L] [CharP L q] {w : L} (hw : IsPrimitiveRoot w p)
local notation "F₀" => f E h hw
local notation "d" => localReal E h hv hw (delta hv)
local notation "π" => ρ q L
local notation "i" => incl q L

theorem image : F₀ (φ δ) = i d := by
  rw [delta_image,map_sub,map_ofNat,map_add,map_inv₀,map_sub,map_ofNat,map_add,map_inv₀,f_embed]

include odd in
theorem lift (unit : ¬(q:ℤ) ∣ a) (power : b=(q:ℤ)^(m+1)*D)
    (eq : y^q=1-δ*t a b v j*(1-t a b v j)) :
    ∃ u s c : W q L,
      i u=F₀ (φ y) ∧ i s=F₀ (φ (t a b v j)) ∧ π s=0 ∧
      u^q=1-d*(q:W q L)^(m+1)*c ∧ π c=(D:L)/(a:L)*phase w j^q := by
  let A := disk h ε odd hw
  let z := ((liftRoot q w)^q)^j.val
  obtain ⟨s,c,es,rz,sc,rc⟩ := VariableOrbitShiftDepth.lift A.onto A.kernel unit power z i
  have ht : i s=F₀ (φ (t a b v j)) := by
    simp only [es,t,map_div₀,map_mul,map_intCast,map_pow,map_add,f_embed,z,Z]
  have eq' : (F₀ (φ y))^q=i (1-d*(q:W q L)^(m+1)*c) := by
    have e : (F₀ (φ y))^q=1-F₀ (φ δ)*F₀ (φ (t a b v j))*(1-F₀ (φ (t a b v j))) := by
      rw [←map_pow F₀,←map_pow φ,eq]
      simp only [map_sub,map_one,map_mul]
    rw [e,←ht,image,←map_one i,←map_sub,←map_mul,←map_mul,←map_sub,mul_assoc,sc,mul_assoc]
  obtain ⟨u,eu,ue⟩ := VariableOrbitShiftLift.integral E h hv hw y eq'
  refine ⟨u,s,c,eu,ht,rz,ue,?_⟩
  rw [rc,show π z=phase w j^q by dsimp [z,phase];rw [map_pow,map_pow,residue_liftRoot,pow_right_comm]]

#print axioms image
#print axioms lift

end
end Proofs.Beal.VariableOrbitShiftChart
