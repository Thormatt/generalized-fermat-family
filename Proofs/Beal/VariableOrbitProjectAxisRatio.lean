module

public import Proofs.Beal.VariableOrbitProjectAxisLinear
import Mathlib.Tactic

/-! # Shifted linear ratios by conjugation of the common power -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectAxisRatio
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField
open VariableOrbitProjectAxisLinear (Data)
open VariableOrbitRaySlopeCharacter (aut root)
variable {p q k : ℕ} [hp : Fact p.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {a b : ℤ} {z : K} (hz : IsPrimitiveRoot z p)
    (data : Data p q k a b z)
include hz data

theorem shifted (i : ZMod p) (hi : i≠0) :
    (a:K)+b*z^i.val≠0 ∧ ∃ v : K, (p:K)^k*((a:K)+b*z^i.val)=v^q := by
  let u := Units.mk0 i hi
  let σ := aut K u
  have image : σ ((a:K)+b*z)=(a:K)+b*z^i.val := by
    dsimp only [σ]
    rw [map_add,map_mul,map_intCast,map_intCast,root hz u]
    rfl
  rw [←image]
  refine ⟨(map_ne_zero σ).mpr data.ne,?_⟩
  obtain ⟨v,hv⟩ := data.power
  refine ⟨σ v,?_⟩
  rw [←map_pow,←hv,map_mul,map_pow,map_natCast]

theorem ratio (i j : ZMod p) (hi : i≠0) (hj : j≠0) :
    ∃ v : K, v^q = ((a:K)+b*z^i.val) / ((a:K)+b*z^j.val) := by
  obtain ⟨v,hv⟩ := (shifted hz data i hi).2
  obtain ⟨u,hu⟩ := (shifted hz data j hj).2
  refine ⟨v/u,?_⟩
  rw [div_pow,←hv,←hu,mul_div_mul_left _ _
    (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero))]

#print axioms shifted
#print axioms ratio

end
end Proofs.Beal.VariableOrbitProjectAxisRatio
