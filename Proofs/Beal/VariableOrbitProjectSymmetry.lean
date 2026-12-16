module

public import Proofs.Beal.VariableOrbitProjectTwistGlobal
public import Proofs.Beal.VariableOrbitProjectEquation
import Mathlib.Tactic

/-! # The diagonal point is negative under inversion and fixed by the tame generator -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectSymmetry
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableCover VariableLocalization VariableRealFactor
open VariableOrbitProjectIntegralPoint (normalized)
open VariableAwayFields (Range z z_primitive j embed)
open VariableOrbitProjectTwistGlobal (fixed square)
open VariableOrbitRayTame (gal)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] [IsCMField B]
    {v : B} (h : Range p q) (hv : IsPrimitiveRoot v p)
    {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    {n : ℕ} {β : E} (scale : 2*β=(p:E)^n)
local notation "θ" => RingEquiv.toRingHom (j E h)
local notation "σ₀" => RingEquiv.toRingHom (AlgEquiv.toRingEquiv (gal h E gen))
local notation "i₀" => embed E hv (z_primitive E h)
local notation "j₀" => classMap q θ (square scale θ)
local notation "s₀" => classMap q σ₀ (square scale σ₀)

def liftReal (y : O B) : E := i₀ (algebraMap (O B) B y)

theorem real (y : O B) : θ (liftReal E h hv y)=liftReal E h hv y := by
  change j E h (i₀ (algebraMap (O B) B y))=_
  rw [VariableAwayFields.restrict]
  change i₀ (IsCMField.complexConj B ((y:F B):B))=i₀ ((y:F B):B)
  rw [IsCMField.complexConj_apply_eq_self]

omit [IsCMField B] in
theorem tame (y : O B) : σ₀ (liftReal E h hv y)=liftReal E h hv y := by
  have e : ((σ₀).comp i₀).toRatAlgHom=(i₀).toRatAlgHom := by
    apply (hv.powerBasis ℚ).algHom_ext
    rw [hv.powerBasis_gen ℚ]
    exact VariableOrbitRayTame.fix h gen E (hv.map_of_injective (i₀).injective).pow_eq_one
  exact DFunLike.congr_fun e (algebraMap (O B) B y)

theorem inverted (N S : ℤ) : θ (normalized E (z E h) N S) = -normalized E (z E h) N S := by
  have nz := (z_primitive E h).ne_zero hp.out.ne_zero
  have add := VariableOrbitProjectWittDigit.plus h.odd (z_primitive E h)
  have add' : 1+(z E h)⁻¹ ≠ 0 := by
    rw [show 1+(z E h)⁻¹=(1+z E h)/z E h by field_simp;ring]
    exact div_ne_zero add nz
  have frac : (1-(z E h)⁻¹)/(1+(z E h)⁻¹) = -((1-z E h)/(1+z E h)) := by
    rw [←neg_div,div_eq_div_iff add' add]
    field_simp
    ring
  have e : θ (z E h)=(z E h)⁻¹ := VariableAwayFields.j_z E h (z_primitive E h).pow_eq_one
  rw [normalized,map_mul,map_div₀,map_div₀,map_intCast,map_intCast,map_sub,map_add,map_one,e,
    frac,mul_neg]

variable [IsDedekindDomain (Cover q (β^2))]
    {N S u : ℤ} {y : O B}
local notation "X" => -liftReal E h hv y / (u:E)^2
local notation "Y" => β*normalized E (z E h) N S

theorem signs (pt : X ^ q=Y ^ 2-β^2) (ny : Y ≠ 0) :
    j₀ (pointIdealClass X Y pt)=(pointIdealClass X Y pt)⁻¹ ∧
      s₀ (pointIdealClass X Y pt)=pointIdealClass X Y pt := by
  have zt : σ₀ (z E h)=z E h := VariableOrbitRayTame.fix h gen E (z_primitive E h).pow_eq_one
  constructor
  · rw [←point_inverse X Y pt ny]
    apply point_class_map
    · rw [map_div₀,map_neg,real,map_pow,map_intCast]
    · rw [map_mul,fixed scale,inverted,mul_neg]
  apply point_class_map
  · rw [map_div₀,map_neg,tame,map_pow,map_intCast]
  · rw [map_mul,fixed scale,normalized,map_mul,map_div₀,map_div₀,map_intCast,map_intCast,
      map_sub,map_add,map_one,zt]

#print axioms real
#print axioms tame
#print axioms signs

end
end Proofs.Beal.VariableOrbitProjectSymmetry
