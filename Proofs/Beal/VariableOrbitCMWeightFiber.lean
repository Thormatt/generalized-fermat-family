module

public import Proofs.Beal.VariableOrbitCMWeightSum
import Mathlib.Tactic

/-! # The quadratic weight and cancellation over each q-fiber -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMWeightFiber
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open Finset
open VariableAwayFields (Range exponent residue_square)
open VariableOrbitCMKernel (kernel x delta)
open VariableOrbitCMFloor (t)
open VariableOrbitCMWeightSum (total)
open VariableOrbitCMLift (red)
open VariableOrbitCMTeich (lift)
open VariableOrbitCompositeProjection (pair spec)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "U" => (ZMod (p*q))ˣ
local notation "R" => ZMod (q^2)

def W (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (j : ℕ) :
    (ZMod (p*q))ˣ →* ZMod (q^2) where
  toFun u := ((quadraticChar (ZMod p)
    (ZMod.unitsMap (dvd_mul_right p q) u:ZMod p):ℤ):ZMod (q^2)) *
      (lift q (ZMod.unitsMap (dvd_mul_left q p) u):ZMod (q^2))^j
  map_one' := by simp
  map_mul' u v := by
    simp only [map_mul,Units.val_mul,Int.cast_mul,mul_pow]
    ring

theorem weight (j : ℕ) (u : U) :
    W p q j u = (legendreSym p (u.val.val:ℤ):R)*(u.val.val:R)^(q*j) := by
  have e : (((ZMod.unitsMap (dvd_mul_left q p) u:ZMod q).val:ℕ):ZMod q) = u.val.val := by
    rw [ZMod.natCast_zmod_val,ZMod.unitsMap_val,ZMod.cast_eq_val]
  simp only [W,MonoidHom.coe_mk,OneHom.coe_mk,legendreSym,Int.cast_natCast,
    VariableOrbitCMTeich.formula,VariableOrbitCMTeich.power e,pow_mul]
  rw [ZMod.unitsMap_val,ZMod.cast_eq_val]

def value (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (j : ℕ)
    (f : (ZMod (p*q))ˣ → ℤ) : ZMod (q^2) := ∑ u : (ZMod (p*q))ˣ, (f u:ZMod (q^2))*W p q j u

variable (h : Range p q) {j : ℕ}

theorem crt (j : ℕ) (a : (ZMod p)ˣ) (b : (ZMod q)ˣ) :
    W p q j (pair h.ne.symm (a,b)) =
      ((quadraticChar (ZMod p) a:ℤ):R)*(lift q b:R)^j := by
  have he : ZMod.unitsMap (dvd_mul_left q p) (pair h.ne.symm (a,b)) = b := by
    apply Units.ext
    rw [ZMod.unitsMap_val,ZMod.cast_eq_val,(spec h.ne.symm a b).2]
  simp only [W,MonoidHom.coe_mk,OneHom.coe_mk,he]
  rw [ZMod.unitsMap_val,ZMod.cast_eq_val,(spec h.ne.symm a b).1]

theorem rotate (j : ℕ) (f : U → ℤ) (a : U) (ha : a * a = 1) :
    value p q j (fun u => f (a*u)) = W p q j a * value p q j f := by
  unfold value
  rw [mul_sum]
  symm
  refine Fintype.sum_bijective _ (Group.mulLeft_bijective a) _ _ ?_
  intro u
  simp only [←mul_assoc,ha,one_mul,map_mul]
  ring

theorem folded (three : p%4=3) (ev : Even j) (f : U → ℤ) :
    value p q j (VariableOrbitCMKernel.fold h f) = 4 * value p q j f := by
  have l := legendreSym.at_neg_one (p:=p) (by omega)
  rw [ZMod.χ₄_nat_three_mod_four three,legendreSym,Int.cast_neg,Int.cast_one] at l
  have a : W p q j (-1) = -1 := by
    rw [← VariableOrbitCompositeProjection.neg h.ne.symm,crt h,Units.val_neg,Units.val_one,l,
      ← Units.val_pow_eq_pow_val,← map_pow,ev.neg_one_pow,map_one,Units.val_one]
    simp
  have b : W p q j (exponent h) = -1 := by
    change W p q j (pair h.ne.symm (-1,1)) = -1
    rw [crt h,Units.val_neg,Units.val_one,l,map_one,Units.val_one]
    simp
  have d : W p q j (-exponent h) = 1 := by
    rw [← neg_one_mul (exponent h),map_mul,a,b,neg_mul_neg,one_mul]
  have sq : exponent h * exponent h = 1 := Units.ext (residue_square h)
  have first : value p q j (fun u => f (-u)) = W p q j (-1) * value p q j f := by
    simpa only [neg_one_mul] using rotate j f (-1) (by simp)
  have second := rotate j f (-exponent h) (by rw [neg_mul_neg,sq])
  have third := rotate j f (exponent h) sq
  have decomp : value p q j (VariableOrbitCMKernel.fold h f) =
      value p q j f - value p q j (fun u => f (-u)) +
        (value p q j (fun u => f (-exponent h * u)) - value p q j (fun u => f (exponent h * u))) := by
    simp only [value,VariableOrbitCMKernel.fold,Int.cast_sub,Int.cast_add,add_mul,sub_mul,
      sum_add_distrib,sum_sub_distrib]
  rw [decomp,first,second,third,a,b,d]
  ring

theorem projected (three : p%4=3) (ev : Even j) :
    total h j = 4 * value p q j (x p q) := by
  have eq : total h j = value p q j (kernel h) := by
    rw [total,← VariableOrbitCMBlock.kernel_eq,value]
    simp only [weight,mul_assoc]
  have e : value p q j (kernel h) = 4 * value p q j delta +
      value p q j (VariableOrbitCMKernel.fold h (fun u => x p q u - delta u)) := by
    simp only [value,kernel,Int.cast_add,Int.cast_mul,Int.cast_ofNat,add_mul,
      mul_assoc,sum_add_distrib,mul_sum]
  rw [eq,e,folded h three ev]
  simp only [value,Int.cast_sub,sub_mul,sum_sub_distrib]
  ring


theorem unit_of_red {x : R} (nz : red q x ≠ 0) : IsUnit x := by
  have ne : ¬q ∣ x.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa only [red,ZMod.castHom_apply,ZMod.cast_eq_val] using nz
  have e := (ZMod.isUnit_natCast_iff_not_dvd_pow hq.out (by decide : 0<2)).mpr ne
  rwa [ZMod.natCast_zmod_val] at e

theorem sum_zero (lo : 0<j) (hi : j<q-1) :
    ∑ b : (ZMod q)ˣ, (lift q b:R)^j = 0 := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod q)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hg
  have unit : IsUnit ((lift q g:R)^j-1) := by
    apply unit_of_red
    rw [map_sub,map_one,map_pow,VariableOrbitCMTeich.reduce,sub_ne_zero]
    intro eq
    have dv := orderOf_dvd_iff_pow_eq_one.mpr
      (show g^j = 1 from Units.ext (by rw [Units.val_pow_eq_pow_val,eq,Units.val_one]))
    rw [hg] at dv
    exact hi.not_ge (Nat.le_of_dvd lo dv)
  apply unit.mul_right_eq_zero.mp
  rw [sub_mul,one_mul,sub_eq_zero,mul_sum]
  refine Fintype.sum_bijective _ (Group.mulLeft_bijective g) _ _ ?_
  intro b
  rw [map_mul,Units.val_mul,mul_pow]

include h in
theorem constant (lo : 0<j) (hi : j<q-1) (f : ZMod p → ℤ) :
    value p q j (fun u => f (u.val.val:ZMod p)) = 0 := by
  unfold value
  rw [←Equiv.sum_comp (pair h.ne.symm).toEquiv,Fintype.sum_prod_type]
  apply sum_eq_zero
  intro a _
  have he (b : (ZMod q)ˣ) := (spec h.ne.symm a b).1
  change (∑ b : (ZMod q)ˣ, (f ((pair h.ne.symm (a,b)).val.val:ZMod p):R) *
    W p q j (pair h.ne.symm (a,b))) = 0
  simp only [crt h,he,
    ←mul_assoc,←mul_sum,sum_zero lo hi,mul_zero]

include h in
theorem mixed (lo : 0<j) (hi : j<q-1) :
    value p q j (x p q) = ((q:R)-1) * value p q j (t q) := by
  have e := constant h lo hi (fun v => ((v/q).val:ℤ)-(((p:ℤ)-1)*((q:ℤ)-1))/2)
  have d (u : U) : x p q u = ((q:ℤ)-1)*t q u +
      ((((u.val.val:ZMod p)/q).val:ℤ)-(((p:ℤ)-1)*((q:ℤ)-1))/2) := by
    rw [VariableOrbitCMBlock.simplify h,VariableOrbitCMBlock.cheap,
      VariableOrbitCMBlock.missing,add_sub_assoc]
  conv_rhs => rw [← add_zero (((q:R)-1) * value p q j (t q)), ← e]
  simp only [value,d,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_one,
    add_mul,mul_assoc,sum_add_distrib,mul_sum]

#print axioms projected
#print axioms mixed

end
end Proofs.Beal.VariableOrbitCMWeightFiber
