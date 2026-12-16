module

public import Proofs.Beal.VariableOrbitClassGenerate
public import Proofs.Beal.VariableOrbitClassPlace
public import Proofs.Beal.VariableOrbitJacobiFull
import Mathlib.Tactic

/-! # Mixed Jacobi and residue-weight relations on the whole ideal class group -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitClassGlobal
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open NumberField VariableClassAction
open VariableOrbitRaySlopeCharacter (aut root)
variable {p q : ℕ} [hp : Fact p.Prime]
local notation "U" => (ZMod p)ˣ
open VariableOrbitJacobiInterface
open VariableQuotient (j jO)
variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {p} ℚ K] {z : K} (hz : IsPrimitiveRoot z p)
open VariableOrbitJacobiFull (product criterion)
open VariableOrbitJacobiMixed (lower)
include hz

omit [IsCMField K] in
theorem norm (C : ClassGroup (𝓞 K)) : ∏ i : U, action K (aut K i⁻¹) C=1 := by
  apply VariableOrbitClassGenerate.test (p:=p) (product K (univ : Finset U)) _ C
  intro P h
  obtain ⟨ℓ,hl,φ,ker,hφ⟩ := VariableOrbitClassPlace.split hz P h
  apply (criterion K univ _).mpr
  exact ⟨ℓ,VariableOrbitJacobiNorm.factor P φ ker hz hφ⟩

theorem mixed (large : 2<p) (C : ClassGroup (𝓞 K)) (k : U) (ne : k≠ -1) :
    ∏ i ∈ lower k, action K (aut K i⁻¹) C=1 := by
  apply VariableOrbitClassGenerate.test (p:=p) (product K (lower k)) _ C
  intro P h
  obtain ⟨ℓ,hl,φ,ker,hφ⟩ := VariableOrbitClassPlace.split hz P h
  apply (criterion K (lower k) _).mpr
  exact VariableOrbitJacobiMixedDivisor.principal hz P φ ker hφ large k ne

theorem weighted (large : 2<p) (C : ClassGroup (𝓞 K)) :
    ∏ i : U, (action K (aut K i⁻¹) C)^(i:ZMod p).val=1 :=
  VariableOrbitJacobiTotal.weighted _ (norm hz C) (mixed hz large C)

#print axioms norm
#print axioms mixed
#print axioms weighted

end
end Proofs.Beal.VariableOrbitClassGlobal
