module

public import Proofs.Beal.VariableOrbitShiftImage
import Mathlib.Tactic

/-! # Realize both opposite local displacements with a common prime-field multiplier -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftMotion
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

open VariableOrbitShiftFixed (difference)
open VariableOrbitShiftImage (local_center local_point)
open VariableOrbitShiftPoints (ord paired)
variable [Fact (Odd q)]
variable {K : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    (hw : IsPrimitiveRoot w p)
variable {M : Type} [Field M] [Finite M] [CharP M q] {i : K →+* M}
variable [IsDedekindDomain (Cover q (localCurve p q .axis (i w)))]
local notation "Q" => ZMod q
local notation "hi" => hw.map_of_injective i.injective
local notation "F₀" => f E h hi
local notation "ψ" => baseMap E h hi
local notation "σ" => IsCMField.complexConj B
variable {r : ℤ}

theorem motion (solves : VariableSplitSamples.Solves q i)
    (unit : ¬ (q:ℤ) ∣ a) (pos : 1 ≤ m) (power : b=(q:ℤ)^(m+1)*r)
    (eq : y^q=1-δ*t a b v j*(1-t a b v j)) :
    VariableOrbitShiftDiff.Single h odd hw i ((r:Q)/(a:Q)) m j
      (pointIdealClass (F₀ (φ (δ*y))) (F₀ (φ (ord q a b v j))) (local_point E h hv odd hi eq) /
        pointIdealClass (ψ A₀) (ψ B₀) (local_center E h hv odd hi)) := by
  refine VariableOrbitShiftWitt.single E h hv odd hw solves unit pos power eq _ _ rfl ?_ ?_ ?_
  · exact congrArg F₀ (VariableOrbitShiftReference.x E h hv)
  · simp only [baseMap,RingHom.comp_apply,VariableOrbitShiftReference.x,
      Branch.scale,map_div₀,map_pow,map_ofNat]
  · rw [baseMap,RingHom.comp_apply,VariableOrbitShiftReference.y_image,ord,map_mul φ,
      map_mul F₀,map_sub φ,map_one φ,map_mul φ,map_ofNat φ,map_sub F₀,map_one F₀,
      map_mul F₀,map_ofNat F₀]

variable [IsDedekindDomain (Cover q (curve E h hv .axis))]
theorem both (solves : VariableSplitSamples.Solves q i)
    (unit : ¬ (q:ℤ) ∣ a) (pos : 1 ≤ m) (power : b=(q:ℤ)^(m+1)*r)
    (cop : IsCoprime a b) (depth : (q:ℤ)^2 ∣ b) (nz : b≠0) (nj : j≠0)
    (eq : y^q=1-δ*t a b v j*(1-t a b v j)) :
    VariableOrbitShiftDiff.Pair h odd hw i ((r:Q)/(a:Q)) m j
      (classMap q ψ (curve_map E h hv .axis odd hi) (difference E h hv odd a b j y)) := by
  exact ⟨_,_,VariableOrbitShiftImage.image E h hv odd hi cop depth nz nj eq,
    motion E h hv odd hw solves unit pos power eq,
    motion E h hv odd hw solves unit pos power (paired hv eq)⟩

#print axioms motion
#print axioms both

end
end Proofs.Beal.VariableOrbitShiftMotion
