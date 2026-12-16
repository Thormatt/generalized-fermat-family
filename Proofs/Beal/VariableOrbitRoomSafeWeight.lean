module

public import Proofs.Beal.VariableOrbitRoomSafeSigns
import Mathlib.Tactic

/-! # Structure of every residue zero -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomSafeWeight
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

open VariableOrbitRoomSafeSplit (components power value)
open VariableOrbitRoomSafeSigns (formula signs)
variable (η : (ZMod (p*q))ˣ →* K)

theorem data (oq : Odd q) (zero : value η (kernel h) = 0) :
    (η.comp (lift h)) (-1) = -1 ∧ value η (x p q) = 0 ∧
      ∃ j : ℕ, Even j ∧ j < q-1 ∧ ∀ a : P, ∀ b : Q,
        η (pair h.ne.symm (a,b)) = (η.comp (lift h)) a * ι (b:ZMod q)^j := by
  obtain ⟨neg,pos,left⟩ := signs h oq η zero
  have two : (2:K) ≠ 0 := by
    rw [← Nat.cast_ofNat, Ne, CharP.cast_eq_zero_iff K q]
    intro dv
    exact hq.out.ne_one (Nat.eq_one_of_dvd_coprimes oq.coprime_two_right (dvd_refl q) dv)
  refine ⟨left,?_,?_⟩
  · rw [formula,neg,pos] at zero
    have d : value η (fun u => x p q u - delta u) = value η (x p q) - 1 := by
      simp [value,Int.cast_sub,sub_mul,sum_sub_distrib,delta,ite_mul]
    rw [d] at zero
    apply mul_left_cancel₀ (mul_ne_zero two two)
    linear_combination zero
  obtain ⟨j,hi,hj⟩ := power (η.comp (right h))
  refine ⟨j,?_,hi,fun a b => ?_⟩
  · apply (neg_one_pow_eq_one_iff_even (R:=K)
      (fun e => two (by linear_combination -e))).mp
    have e := hj (-1)
    rw [MonoidHom.comp_apply,right_neg,pos,Units.val_neg,Units.val_one,map_neg,map_one] at e
    exact e.symm
  rw [components h,hj]

#print axioms data

end
end Proofs.Beal.VariableOrbitRoomSafeWeight
