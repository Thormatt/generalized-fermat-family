module

public import Proofs.Beal.VariableOrbitProjectSymmetry
import Mathlib.Tactic

/-! # A signed point from the actual simultaneous power equations in the maximal real field -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectDiagonal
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

open VariableOrbitProjectSymmetry (liftReal signs)
variable {a b u : ℤ} {e k : ℕ} {y : O B}
local notation "δ" => 2-(z E h+(z E h)⁻¹)
local notation "Y" => β*normalized E (z E h) (a-b) (a+b)
local notation "X" => -liftReal E h hv y / (u:E)^2

theorem equation (factor : (p:O B)^(2*k)*quadratic hv a b = (4-delta hv)*y^q) :
    (p:E)^(2*k)*(((a:E)+b)^2-δ*((a:E)*b))=(4-δ)*liftReal E h hv y^q := by
  have e := congrArg (algebraMap (O B) B) factor
  simp only [quadratic,map_mul,map_natCast,map_pow,map_sub,map_add,map_intCast,map_ofNat,map_delta] at e
  have f := congrArg i₀ e
  simp only [map_mul,map_natCast,map_pow,map_sub,map_add,map_intCast,map_ofNat,
    map_inv₀,VariableAwayFields.embed_root] at f
  exact f

variable [IsDedekindDomain (Cover q (β^2))]

include gen in
theorem setup (odd : Odd q) (cop : IsCoprime a b) (sum : a+b=(p:ℤ)^e*u^q)
    (ns : ¬(q:ℤ) ∣ a+b) (shape : 2*β=(p:E)^(e+k)) (ne : β≠0)
    (factor : (p:O B)^(2*k)*quadratic hv a b = (4-delta hv)*y^q) :
    ∃ pt : X^q=Y^2-β^2,
      classMap q θ (square shape θ) (pointIdealClass X Y pt)=(pointIdealClass X Y pt)⁻¹ ∧
      classMap q σ₀ (square shape σ₀) (pointIdealClass X Y pt)=pointIdealClass X Y pt := by
  have nz : a+b≠0 := fun e => ns (e ▸ dvd_zero _)
  have hz := z_primitive E h
  have plus := VariableOrbitProjectWittDigit.plus h.odd hz
  have ny : Y ≠ 0 := by
    have minus : a-b≠0 := VariableOrbitProjectDepth.diff h.odd cop sum
    exact mul_ne_zero ne (mul_ne_zero
      (div_ne_zero (Int.cast_ne_zero.mpr minus) (Int.cast_ne_zero.mpr nz))
      (div_ne_zero (sub_ne_zero.mpr (hz.ne_one hp.out.one_lt).symm) plus))
  have pt := VariableOrbitProjectEquation.point odd (hz.ne_zero hp.out.ne_zero) plus nz
    hq.out.pos sum shape (equation E h hv factor)
  exact ⟨pt,signs E h hv gen shape pt ny⟩

#print axioms equation
#print axioms setup

end
end Proofs.Beal.VariableOrbitProjectDiagonal
