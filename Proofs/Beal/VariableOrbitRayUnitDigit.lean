module

public import Proofs.Beal.VariableOrbitRayShiftLocal
public import Proofs.Beal.VariableUnits
import Mathlib.Tactic

/-! # The first split digit of a real circular unit

The norm of the generator at index a is evaluated by taking the
difference of two logarithmic derivatives. The image of the norm of
1−ζ^a has digit 2 d(w^a), since inversion preserves d.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayUnitDigit
open NumberField Polynomial VariableWitt VariableUnits
open VariableOrbitRayShiftDigit VariableOrbitRayShiftDouble
noncomputable section
set_option maxHeartbeats 1000000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] {w : ZMod q}
local notation "Q" => ZMod q
local notation "R" => W q (ZMod q)
local notation "π" => ρ q (ZMod q)
local notation "Z" => liftRoot q (L:=ZMod q)

def factor (p q : ℕ) [Fact q.Prime] (w : ZMod q) : W q (ZMod q) :=
  2 - (liftRoot q w + (liftRoot q w)^(p-1))

theorem formula (hw : IsPrimitiveRoot w p) :
    factor p q w = (1 - Z w)*(1 - Z w⁻¹) := by
  have inv : w^(p-1) = w⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [←pow_succ,Nat.sub_add_cancel hp.out.one_le,hw.pow_eq_one]
  rw [factor,←liftRoot_pow,inv]
  have prod : Z w * Z w⁻¹ = 1 := by
    rw [liftRoot,liftRoot,←map_mul,mul_inv_cancel₀ (hw.ne_zero hp.out.ne_zero),map_one]
  linear_combination -prod

theorem nonzero (hw : IsPrimitiveRoot w p) : π (factor p q w) ≠ 0 := by
  rw [formula hw,map_mul]
  exact mul_ne_zero (minus_unit hw) (minus_unit hw.inv)

theorem twice (odd : Odd q) (hw : IsPrimitiveRoot w p) :
    D (factor p q w) = 2*d q w := by
  rw [formula hw,product (minus_unit hw) (minus_unit hw.inv),←d_eq,←d_eq,d_inv odd hw,two_mul]

variable {K : Type*} [Field K] [NumberField K] {z : K} (hz : IsPrimitiveRoot z p)

set_option backward.isDefEq.respectTransparency false in
theorem evaluate [IsCyclotomicExtension {p} ℚ K] (hw : IsPrimitiveRoot w p) :
    ∃ φ : 𝓞 K →+* R, φ hz.toInteger = Z w := by
  let f : 𝓞 K →ₐ[ℤ] R := hz.integralPowerBasis.lift (Z w) (by
    rw [IsPrimitiveRoot.integralPowerBasis_gen,←minpoly.algebraMap_eq
      (show Function.Injective (algebraMap (𝓞 K) K) from RingOfIntegers.coe_injective)]
    change aeval _ (minpoly ℤ z) = 0
    rw [←show cyclotomic p ℤ = minpoly ℤ z from cyclotomic_eq_minpoly hz hp.out.pos,
      aeval_def,eval₂_eq_eval_map,map_cyclotomic]
    exact (liftRoot_primitive q hw).isRoot_cyclotomic hp.out.pos)
  refine ⟨f.toRingHom,?_⟩
  rw [←hz.integralPowerBasis_gen]
  exact PowerBasis.lift_gen ..

def unit (i : J p) : 𝓞 K := embed K (circular hz i : VariableRealFactor.O K)

theorem isUnit (i : J p) : IsUnit (unit hz i) := (circular hz i).isUnit.map (embed K)

theorem unit_digit [IsCMField K] (odd : Odd q) (hw : IsPrimitiveRoot w p)
    (φ : 𝓞 K →+* R) (hφ : φ hz.toInteger = Z w) (i : J p) :
    D (φ (unit hz i)) = 2*(d q (w^(i.val+2))-d q w) := by
  have e : factor p q w * φ (unit hz i) = factor p q (w^(i.val+2)) := by
    have e := congrArg φ (circular_embed hz i)
    simp only [map_mul,map_sub,map_add,map_ofNat,map_pow,hφ] at e
    rw [factor,factor,liftRoot_pow,pow_right_comm (Z w) (i.val+2)]
    exact e
  have eq := congrArg D e
  rw [product (nonzero hw) (((isUnit hz i).map φ).map π).ne_zero,twice odd hw,
      twice odd (hw.pow_of_coprime _ (coprime_index i))] at eq
  linear_combination eq

#print axioms evaluate
#print axioms unit_digit

end
end Proofs.Beal.VariableOrbitRayUnitDigit
