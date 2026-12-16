module

public import Proofs.Beal.VariableOrbitCMFourier
import Mathlib.Tactic

/-! # The primitive value at a prime from the unramified part of the level -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMPrimitive
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset DirichletCharacter
open VariableOrbitZeta (Character)
open scoped Classical
variable {N : ℕ} [NeZero N]
local notation "U" => (ZMod N)ˣ
set_option maxHeartbeats 1800000

open VariableOrbitCMFourier (characters)
variable {p m : ℕ} (dv : m ∣ N)

theorem factors (χ : Character N) :
    χ ∈ characters (ZMod.unitsMap dv).ker ↔ χ.FactorsThrough m := by
  rw [VariableOrbitCMFourier.mem,factorsThrough_iff_ker_unitsMap dv]
  constructor
  · intro h u hu
    exact Units.ext (h u hu)
  intro h u hu
  exact congrArg Units.val (show χ.toUnitHom u=1 from h hu)

theorem value (cop : p.Coprime m) (lift : U) (red : (ZMod.unitsMap dv lift : ZMod m)=p)
    {χ : Character N} (mem : χ ∈ characters (ZMod.unitsMap dv).ker) :
    χ.primitiveCharacter (p:ZMod χ.conductor)=χ (lift:ZMod N) := by
  obtain ⟨_,ψ,rfl⟩ := (factors dv _).mp mem
  have eq := primitiveCharacter_changeLevel_apply dv ψ (p:ℤ)
  simp only [Int.cast_natCast] at eq
  rw [eq,SeventeenCharacterEulerFactors.primitive_value ψ cop,
    changeLevel_eq_cast_of_dvd,←ZMod.unitsMap_val dv,red]

theorem zero (split : N=m ∨ N=p*m)
    {χ : Character N} (mem : χ ∉ characters (ZMod.unitsMap dv).ker) :
    χ.primitiveCharacter (p:ZMod χ.conductor)=0 := by
  by_contra nonzero
  have ok : IsUnit (p : ZMod χ.conductor) := MulChar.apply_ne_zero_iff.mp nonzero
  have small := ((ZMod.isUnit_iff_coprime ..).mp ok).symm
  have hc : χ.conductor ∣ m := by
    rcases split with e|e
    · exact e ▸ χ.conductor_dvd_level
    exact small.dvd_mul_left.mp (e ▸ χ.conductor_dvd_level)
  exact mem ((factors dv _).mpr ((mem_conductorSet_iff_conductor_dvd χ dv).mpr hc))

#print axioms factors
#print axioms value
#print axioms zero

end
end Proofs.Beal.VariableOrbitCMPrimitive
