module

public import Proofs.Beal.VariableOrbitJacobiFull
public import Proofs.Beal.VariableOrbitJacobiLinear
import Mathlib.Tactic

/-! # Apply the residue-weight test to the class of a solution ideal -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiLinearSum
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open NumberField VariableClassAction
open VariableOrbitRaySlopeCharacter (aut root)
variable {p q : ℕ} [hp : Fact p.Prime]
local notation "U" => (ZMod p)ˣ
open VariableOrbitJacobiLinear
open VariableQuotient (j jO)
variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {p} ℚ K] {z : K} (hz : IsPrimitiveRoot z p)
open VariableOrbitJacobiConjugate (conjugation)

omit [IsCMField K] in
theorem relations {C : ClassGroup (𝓞 K)}
    (ann : ∏ i : U, (action K (aut K i⁻¹) C)^(i:ZMod p).val=1) (b : U) :
    ∏ i : U, (action K (aut K (b*i⁻¹)) C)^(i:ZMod p).val=1 := by
  have e := congrArg (action K (aut K b)) ann
  rw [map_prod,map_one] at e
  simpa only [map_pow,map_mul,MulAut.mul_apply] using e

include hz
theorem fixed (odd : Odd q) (s : U) {L : ℕ → ℕ} (test : Certificate q s L)
    {C : ClassGroup (𝓞 K)} (ann : ∏ i : U, (action K (aut K i⁻¹) C)^(i:ZMod p).val=1) (kill : C^q=1)
    (inv : action K (j K).toRingEquiv C=C⁻¹) : action K (aut K s) C=C := by
  let f (i : U) := action K (aut K i) C
  have tors (i) : f i^q=1 := by rw [show f i=_ from rfl,←map_pow,kill,map_one]
  have comb := VariableOrbitJacobiLinear.combine f tors (relations ann) s test
  have neg (i : U) : f (-i)=(f i)⁻¹ := by
    unfold f
    rw [←mul_neg_one i,map_mul,conjugation hz,map_mul,MulAut.mul_apply,inv,map_inv]
  have e : f 1=C := by simp [f]
  rw [neg s,neg 1,e] at comb
  have a : (f s/C)^2=1 := by
    rw [sq,mul_eq_one_iff_eq_inv,inv_div,div_eq_mul_inv,div_eq_mul_inv,comb]
  have b : (f s/C)^q=1 := by rw [div_pow,tors,kill,div_one]
  change f s=C
  apply div_eq_one.mp
  rw [←orderOf_eq_one_iff,←Nat.dvd_one,←odd.coprime_two_right]
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one b) (orderOf_dvd_of_pow_eq_one a)

#print axioms relations
#print axioms fixed

end
end Proofs.Beal.VariableOrbitJacobiLinearSum
