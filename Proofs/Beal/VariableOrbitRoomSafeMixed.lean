module

public import Proofs.Beal.VariableOrbitRoomSafeWeight
public import Proofs.Beal.VariableOrbitCMWeightTwist
import Mathlib.Tactic

/-! # The mixed contribution of an arbitrary residue character -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomSafeMixed
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableAwayFields (Range exponent residue_square)
open VariableOrbitRankArithmetic (Preliminary)
open VariableOrbitCMKernel (kernel x delta)
open VariableOrbitCompositeProjection (pair spec)
open VariableOrbitCMLineQuadratic (lift)
open VariableOrbitCMWeightIndex (right right_neg)
open VariableWitt (W ρ)
open scoped Classical
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (h : Range p q)
    {K : Type*} [Field K] [CharP K q]
local notation "N" => (p*q)
local notation "U" => (ZMod (p*q))ˣ
local notation "P" => (ZMod p)ˣ
local notation "Q" => (ZMod q)ˣ
local notation "D" => DirichletCharacter (W q K) N
local notation "ι" => ZMod.castHom (dvd_refl q) K
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 220000

open VariableOrbitRoomSafeSplit (value)
open VariableOrbitCMFloor (t)
variable (η : (ZMod (p*q))ˣ →* K) (φ : (ZMod p)ˣ →* K)
variable {j : ℕ}
open VariableOrbitCMLift (red)
open VariableOrbitGeneralIntervals (index)
open VariableOrbitUniversalRows (partialSum)
open VariableOrbitUniversalCut (scale)
open VariableOrbitCMWeightInterval (correction)

variable (ev : ∀ a : (ZMod p)ˣ, ∀ b : (ZMod q)ˣ, η (pair h.ne.symm (a,b)) =
  φ a * ZMod.castHom (dvd_refl q) K (b:ZMod q)^j)

theorem sum_zero (lo : 0<j) (hi : j<q-1) :
    ∑ b : Q, ι (b:ZMod q)^j = 0 := by
  have e := congrArg (red q) (VariableOrbitCMWeightFiber.sum_zero lo hi)
  simp only [map_sum,map_pow,VariableOrbitCMTeich.reduce,map_zero] at e
  simpa only [map_sum,map_pow,map_zero] using congrArg (ι) e

include ev in
theorem constant (lo : 0<j) (hi : j<q-1) (f : ZMod p → ℤ) :
    value η (fun u => f (u.val.val:ZMod p)) = 0 := by
  unfold value
  rw [←Equiv.sum_comp (pair h.ne.symm).toEquiv,Fintype.sum_prod_type]
  apply sum_eq_zero
  intro a _
  have he (b : (ZMod q)ˣ) := (spec h.ne.symm a b).1
  change (∑ b : (ZMod q)ˣ, (f ((pair h.ne.symm (a,b)).val.val:ZMod p):K) *
    η (pair h.ne.symm (a,b))) = 0
  simp only [ev,he,
    ←mul_assoc,←mul_sum,sum_zero lo hi,mul_zero]

include ev in
theorem mixed (lo : 0<j) (hi : j<q-1) :
    value η (x p q) = ((q:K)-1) * value η (t q) := by
  have e := constant h η φ ev lo hi (fun v => ((v/q).val:ℤ)-(((p:ℤ)-1)*((q:ℤ)-1))/2)
  have d (u : U) : x p q u = ((q:ℤ)-1)*t q u +
      ((((u.val.val:ZMod p)/q).val:ℤ)-(((p:ℤ)-1)*((q:ℤ)-1))/2) := by
    rw [VariableOrbitCMBlock.simplify h,VariableOrbitCMBlock.cheap,
      VariableOrbitCMBlock.missing,add_sub_assoc]
  conv_rhs => rw [← add_zero (((q:K)-1) * value η (t q)), ← e]
  simp only [value,d,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_one,
    add_mul,mul_assoc,sum_add_distrib,mul_sum]

#print axioms sum_zero
#print axioms constant
#print axioms mixed

end
end Proofs.Beal.VariableOrbitRoomSafeMixed
