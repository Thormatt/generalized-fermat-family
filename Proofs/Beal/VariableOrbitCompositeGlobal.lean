module

public import Proofs.Beal.VariableOrbitCompositeFull
import Mathlib.Tactic

/-! # Mixed Jacobi annihilators of ideal classes at arbitrary conductors -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCompositeGlobal
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset NumberField VariableClassAction
open VariableOrbitRaySlopeCharacter (aut)
open VariableOrbitCompositeFull (product criterion)
open VariableOrbitCompositeMixed (lower)
variable {N : ℕ} [NeZero N]
local notation "U" => (ZMod N)ˣ
variable (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {N} ℚ K] {z : K} (hz : IsPrimitiveRoot z N)
include hz

theorem norm (C : ClassGroup (𝓞 K)) : ∏ i : U, action K (aut K i⁻¹) C=1 := by
  apply VariableOrbitCompositeFull.test (N:=N) (product K (univ : Finset U)) _ C
  intro P h
  obtain ⟨ℓ,hl,φ,ker,hφ⟩ := VariableOrbitCompositePlace.split hz P h
  apply (criterion K univ _).mpr
  exact ⟨ℓ,VariableOrbitCompositeNorm.factor P φ ker hz hφ⟩

variable [IsCMField K]

theorem mixed (large : 2<N) (C : ClassGroup (𝓞 K)) (k : U) (ne : k≠ -1) :
    ∏ i ∈ lower k, action K (aut K i⁻¹) C=1 := by
  apply VariableOrbitCompositeFull.test (N:=N) (product K (lower k)) _ C
  intro P h
  obtain ⟨ℓ,hl,φ,ker,hφ⟩ := VariableOrbitCompositePlace.split hz P h
  apply (criterion K (lower k) _).mpr
  exact VariableOrbitCompositeMixedDivisor.principal hz P φ ker hφ large k ne

theorem translated (large : 2<N) (C : ClassGroup (𝓞 K)) (k : U) (ne : k≠ -1) (b : U) :
    ∏ i ∈ lower k, action K (aut K (b*i⁻¹)) C=1 := by
  have e := congrArg (action K (aut K b)) (mixed K hz large C k ne)
  rw [map_prod,map_one] at e
  simpa only [map_mul,MulAut.mul_apply] using e

#print axioms norm
#print axioms mixed
#print axioms translated
end
end Proofs.Beal.VariableOrbitCompositeGlobal
