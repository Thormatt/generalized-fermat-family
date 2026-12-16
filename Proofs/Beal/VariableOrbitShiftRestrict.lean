module

public import Proofs.Beal.VariableOrbitCompositeBridge
public import Proofs.Beal.VariableOrbitProjectDual
import Mathlib.Tactic

/-! # Restriction of the composite action to each cyclotomic generator -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftRestrict
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField IsDedekindDomain VariableClassAction
open VariableOrbitRaySlopeCharacter (aut)
open VariableOrbitCompositeProjection (pair spec)
open VariableAwayFields (embed xi_primitive z_primitive)
open IsCyclotomicExtension.Rat
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : VariableAwayFields.Range p q)
local notation "U" => (ZMod p)ˣ
local notation "V" => (ZMod q)ˣ
local notation "W" => (ZMod (p*q))ˣ
local notation "Cl" => ClassGroup (𝓞 E)
local notation "π₀" => pair h.ne.symm
set_option maxHeartbeats 2800000
set_option maxRecDepth 9000

theorem left (a : U) (b : V) {x : E} (hx : x^p=1) :
    aut E (π₀ (a,b)) x=x^(a:ZMod p).val := by
  have eq : x^(p*q)=1 := by rw [pow_mul,hx,one_pow]
  change (galEquivZMod (p*q) E).symm (π₀ (a,b)) x=_
  rw [galEquivZMod_apply_of_pow_eq (p*q) E _ eq,MulEquiv.apply_symm_apply]
  exact pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).mp
    ((spec h.ne.symm a b).1.trans (ZMod.natCast_zmod_val _).symm)) hx

theorem right (a : U) (b : V) {x : E} (hx : x^q=1) :
    aut E (π₀ (a,b)) x=x^(b:ZMod q).val := by
  have eq : x^(p*q)=1 := by rw [Nat.mul_comm,pow_mul,hx,one_pow]
  change (galEquivZMod (p*q) E).symm (π₀ (a,b)) x=_
  rw [galEquivZMod_apply_of_pow_eq (p*q) E _ eq,MulEquiv.apply_symm_apply]
  exact pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).mp
    ((spec h.ne.symm a b).2.trans (ZMod.natCast_zmod_val _).symm)) hx

variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {q} ℚ B]
  {z : B} (hz : IsPrimitiveRoot z q) (f : B →+* E)

include hz in
theorem commute (a : U) (b : V) (x : B) :
    aut E (π₀ (a,b)) (f x)=f (aut B b x) := by
  have eq : ((aut E (π₀ (a,b))).toRingHom.comp f).toRatAlgHom =
      (f.comp (aut B b).toRingHom).toRatAlgHom := by
    apply (hz.powerBasis ℚ).algHom_ext
    rw [hz.powerBasis_gen ℚ]
    change aut E (π₀ (a,b)) (f z) = f (aut B b z)
    rw [VariableOrbitRaySlopeCharacter.root hz,map_pow,
      right E h a b (hz.map_of_injective f.injective).pow_eq_one]
  exact DFunLike.congr_fun eq x

include hz in
theorem fixes (a : U) (x : B) : aut E (π₀ (a,1)) (f x)=f x := by
  rw [commute E h hz f,map_one]
  rfl

#print axioms left
#print axioms right
#print axioms commute
#print axioms fixes

end
end Proofs.Beal.VariableOrbitShiftRestrict
