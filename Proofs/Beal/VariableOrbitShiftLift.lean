module

public import Proofs.Beal.VariableOrbitShiftDepth
public import Proofs.Beal.VariableSplitWittDisk
import Mathlib.Tactic

/-! # Local integrality of the shifted root with a denominator prime to the residue characteristic -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftLift
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableWitt VariableAmbient
open VariableAwayAssembly (f embed integers)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
variable {L : Type*} [Field L] [Finite L] [CharP L q] {w : L}
variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] {v : B}
variable (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p)
    (hw : IsPrimitiveRoot w p)
set_option maxHeartbeats 2600000

theorem integral (y : B) {D : W q L}
    (eq : (f E h hw (embed E h hv y))^q = incl q L D) :
    ∃ Y : W q L, incl q L Y = f E h hw (embed E h hv y) ∧ Y^q = D := by
  let j : U q L →+* T q L := AdjoinRoot.of (phi q L)
  let i := algebraMap (W q L) (U q L)
  have pre : ∃ u : U q L, j u = f E h hw (embed E h hv y) := by
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (𝓞 B) y
    obtain ⟨A,eA⟩ := integers E h hw hv a
    obtain ⟨C,eC⟩ := integers E h hw hv b
    refine ⟨i A / i C,?_⟩
    rw [map_div₀,map_div₀,map_div₀]
    exact congrArg₂ (· / ·) eA eC
  obtain ⟨u,hu⟩ := pre
  have eu : u^q=i D := j.injective (by rw [map_pow,hu,eq];rfl)
  have hi : IsIntegral (W q L) (u^q) := eu.symm ▸ isIntegral_algebraMap
  obtain ⟨Y,rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow hq.out.pos hi
  exact ⟨Y,hu,IsFractionRing.injective (W q L) (U q L) (by rw [map_pow];exact eu)⟩

#print axioms integral

end
end Proofs.Beal.VariableOrbitShiftLift
