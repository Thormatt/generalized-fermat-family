module

public import Proofs.Beal.VariableOrbitJacobiSum
public import Proofs.Beal.VariableOrbitJacobiProduct
import Mathlib.Tactic

/-! # The class action of conjugation and the lower-half product -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiConjugate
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

open IsCyclotomicExtension.Rat
include hz in
theorem conjugation : aut K (-1 : U)=(j K).toRingEquiv := by
  let σ := (galEquivZMod p K).symm (-1)
  have hc : j K z = z⁻¹ := by
    let φ : K →+* ℂ := Classical.choice (inferInstance : Nonempty _)
    apply φ.injective
    rw [map_inv₀,IsCMField.complexEmbedding_complexConj]
    apply (Complex.inv_eq_conj _).symm
    exact Complex.norm_eq_one_of_pow_eq_one (by rw [←map_pow,hz.pow_eq_one,map_one])
      hp.out.ne_zero
  have hs : σ z = z⁻¹ := by
    change aut K (-1 : U) z = _
    rw [root hz]
    apply eq_inv_of_mul_eq_one_left
    rw [←pow_succ,hz.pow_eq_one_iff_dvd,←ZMod.natCast_eq_zero_iff,
      Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val,Units.val_neg,Units.val_one,neg_add_cancel]
  have eq := (hz.powerBasis ℚ).algHom_ext (f := σ.toAlgHom)
    (g := ((j K).restrictScalars ℚ).toAlgHom)
    (by rw [IsPrimitiveRoot.powerBasis_gen]; exact hs.trans hc.symm)
  exact RingEquiv.ext (fun x => DFunLike.congr_fun eq x)

omit [IsCMField K] in
theorem relations {C : ClassGroup (𝓞 K)} (ann : halfProduct K p C=1) (b : U) :
    ∏ i ∈ half p, action K (aut K (b*i⁻¹)) C=1 := by
  have e := congrArg (action K (aut K b)) ann
  change action K (aut K b) (∏ i ∈ half p, action K (aut K i⁻¹) C) =
    action K (aut K b) 1 at e
  rw [map_prod,map_one] at e
  simpa only [map_mul,MulAut.mul_apply] using e

#print axioms conjugation
#print axioms relations

end
end Proofs.Beal.VariableOrbitJacobiConjugate
