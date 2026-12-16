module

public import Proofs.Beal.VariableOrbitRoomSafeMixed
public import Proofs.Beal.VariableOrbitRoomSafeMoment
import Mathlib.Tactic

/-! # The floor carry against a general odd residue character -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomSafeCarry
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

theorem fiber (lo : 0<j) (hi : j<q-1) (a : P) :
    (∑ b : Q, (t q (pair h.ne.symm (a,scale h.ne.symm*b)):K) * ι (b:ZMod q)^j) =
      -ι (red q (correction p q j)) - (p:K)*ι (partialSum q j (index q a)) := by
  have d := congrArg (red q) (VariableOrbitCMWeightInterval.fiber h lo hi a)
  simp only [map_sum,map_mul,map_pow,map_intCast,VariableOrbitCMTeich.reduce,
    map_sub,map_neg,map_natCast,VariableOrbitCMWeightTwist.reduce_block] at d
  simpa only [map_sum,map_mul,map_pow,map_intCast,map_sub,map_neg,map_natCast] using congrArg (ι) d

include ev in
theorem piece (lo : 0<j) (hi : j<q-1) (a : P) :
    (∑ b : Q, (t q (pair h.ne.symm (a,b)):K) * η (pair h.ne.symm (a,b))) =
      ι (scale h.ne.symm:ZMod q)^j * φ a *
        (-ι (red q (correction p q j)) - (p:K)*ι (partialSum q j (index q a))) := by
  rw [← fiber h lo hi a,mul_sum]
  symm
  refine Fintype.sum_bijective _ (Group.mulLeft_bijective (scale h.ne.symm)) _ _ ?_
  intro b
  rw [ev,Units.val_mul,map_mul,mul_pow]
  ring

theorem sum (odd : φ (-1) = -1) (oq : Odd q) : ∑ a : P, φ a = 0 := by
  have e : ∑ a : P, φ a = -∑ a : P, φ a := by
    rw [←sum_neg_distrib]
    refine Fintype.sum_bijective _ (Group.mulLeft_bijective (-1:P)) _ _ ?_
    intro a
    rw [map_mul,odd,neg_one_mul,neg_neg]
  apply mul_left_cancel₀ (VariableOrbitRoomSafeMoment.two (K:=K) oq)
  rw [mul_zero,two_mul,←eq_neg_iff_add_eq_zero]
  exact e

include ev in
theorem vanish (lo : 0<j) (hi : j<q-1) (odd : φ (-1) = -1) (oq : Odd q)
    (zero : value η (t q) = 0) :
    ∑ a : P, ι (partialSum q j (index q a)) * φ a = 0 := by
  have v : value η (t q) = ι (scale h.ne.symm:ZMod q)^j *
      (-ι (red q (correction p q j)) * (∑ a : P, φ a) -
        (p:K) * (∑ a : P, ι (partialSum q j (index q a)) * φ a)) := by
    rw [value,←Equiv.sum_comp (pair h.ne.symm).toEquiv,Fintype.sum_prod_type,
      mul_sum,mul_sum,←sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro a _
    change (∑ b : Q, (t q (pair h.ne.symm (a,b)):K) * η (pair h.ne.symm (a,b))) = _
    rw [piece h η φ ev lo hi]
    ring
  have nz : ι (scale h.ne.symm:ZMod q) ≠ 0 :=
    (map_ne_zero_iff _ (ι).injective).mpr (scale h.ne.symm).ne_zero
  have np : (p:K) ≠ 0 := by
    rw [← map_natCast (ι)]
    exact (map_ne_zero_iff _ (ι).injective).mpr (VariableOrbitUniversalCut.prime_ne h.ne.symm)
  rw [v,sum φ odd oq,mul_zero,zero_sub,mul_eq_zero,neg_eq_zero,mul_eq_zero] at zero
  exact (zero.resolve_left (pow_ne_zero _ nz)).resolve_left np

#print axioms fiber
#print axioms piece
#print axioms sum
#print axioms vanish

end
end Proofs.Beal.VariableOrbitRoomSafeCarry
