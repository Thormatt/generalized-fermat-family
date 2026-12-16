module

public import Proofs.Beal.VariableOrbitMotionPlaces
public import Proofs.Beal.VariableSplitWitt
import Mathlib.Tactic

/-! # Read the increment of an unramified character under coefficient Frobenius -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMotionDigit
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableCover VariableLocalization VariableCusp VariableWitt VariableAmbient
open VariableExclusion (powerClass)

variable {q : ℕ} [Fact q.Prime]
    {M N : Type*} [Field M] [Finite M] [CharP M q] [Field N] [Finite N] [CharP N q]
    {x : PowerClasses q (T q M)} {a : M}

local notation "φ" => VariableOrbitWittInclude.ext q (frobenius M q)
local notation "D" => Reads q (ρ q M) (incl q M)

theorem transport (j : M →+* N) (h : D x a) :
    Reads q (ρ q N) (incl q N) (powerMap q (VariableOrbitWittInclude.ext q j) x) (j a) := by
  obtain ⟨w,z,hz,rfl,rfl⟩ := h
  refine ⟨WittVector.map j w,Units.map (VariableOrbitWittInclude.ext q j).toMonoidHom z,?_,rfl,?_⟩
  · change VariableOrbitWittInclude.ext q j (z:T q M)=_
    rw [hz,VariableOrbitWittInclude.integer,map_add,map_one,map_mul,map_natCast]
  · rw [map_neg]
    rfl

theorem increment (h : D x a) : D (powerMap q φ x / x) (a^q-a) :=
  (transport (frobenius M q) h).div h

theorem fixed (odd : Odd q) (h : D x a) (fix : powerMap q φ x=x) : a^q=a := by
  have g := increment h
  rw [fix,div_self'] at g
  exact sub_eq_zero.mp (VariableSplitWitt.detect odd _ g)

theorem moving (odd : Odd q) (h : D x a) {s : M} (nz : s ≠ 0) (prime : s^q=s)
    (outside : ∀ c : M, c^q=c → a≠s*c) : powerMap q φ x≠x := by
  intro fix
  apply outside (a/s)
  · rw [div_pow,fixed odd h fix,prime]
  · rw [mul_div_cancel₀ _ nz]

#print axioms increment
#print axioms fixed
#print axioms moving

end
end Proofs.Beal.VariableOrbitMotionDigit
