module

public import Proofs.Beal.VariableOrbitRoomSafeWeight
public import Proofs.Beal.VariableOrbitCMWeightPure
import Mathlib.Tactic

/-! # Pure weight in an arbitrary residue field -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomSafePure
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
open VariableOrbitCMProjection (H)
open VariableOrbitCMPure (s)

variable (ev : ∀ a : (ZMod p)ˣ, ∀ b : (ZMod q)ˣ, η (pair h.ne.symm (a,b)) = φ a)
include ev
omit [CharP K q]

theorem average (v : H p q) :
    (∑ u : U, (t q (u / v.val):K) * η u) = value η (t q) := by
  have ker : ZMod.unitsMap (dvd_mul_right p q) v.val = 1 := v.property
  have one : η v.val = 1 := by
    obtain ⟨⟨a,b⟩,e⟩ := (pair h.ne.symm).surjective v.val
    have f : a = 1 := by
      apply Units.ext
      have eq := congrArg Units.val ker
      rwa [←e,ZMod.unitsMap_val,ZMod.cast_eq_val,(spec h.ne.symm a b).1] at eq
    rw [←e,ev,f,map_one]
  symm
  refine Fintype.sum_bijective _ (Group.mulRight_bijective v.val) _ _ ?_
  intro u
  rw [map_mul,one,mul_one,mul_div_cancel_right]

theorem pure_part : value η (x p q) = value η (s p) := by
  have av : (∑ u : U, ((∑ v : H p q, t q (u / v.val):ℤ):K) * η u)
      = ((q:K)-1) * value η (t q) := by
    simp only [Int.cast_sum,sum_mul]
    rw [sum_comm]
    simp only [average h η φ ev,sum_const,card_univ,← Nat.card_eq_fintype_card,
      VariableOrbitCMPure.size h,nsmul_eq_mul,Nat.cast_sub hq.out.one_le,Nat.cast_one]
  unfold value at *
  simp only [x,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_one,
    add_mul,sub_mul,mul_assoc,sum_add_distrib,sum_sub_distrib,←mul_sum]
  rw [av,sub_mul,sub_self,zero_add]


theorem evaluate : value η (x p q) = ((q:K)-1) * ∑ a : P, (a.val.val:K) * φ a := by
  rw [pure_part h η φ ev,value,←Equiv.sum_comp (pair h.ne.symm).toEquiv,
    Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro a _
  change (∑ b : Q, (s p (pair h.ne.symm (a,b)):K) * η (pair h.ne.symm (a,b))) = _
  have he (b : Q) : s p (pair h.ne.symm (a,b)) = a.val.val := by
    have eq := congrArg ZMod.val (spec h.ne.symm a b).1
    rw [ZMod.val_natCast] at eq
    exact congrArg (Nat.cast : ℕ → ℤ) eq
  simp only [he,Int.cast_natCast,ev,sum_const,card_univ,
    ZMod.card_units,nsmul_eq_mul,Nat.cast_sub hq.out.one_le,Nat.cast_one]

#print axioms average
#print axioms pure_part
#print axioms evaluate

end
end Proofs.Beal.VariableOrbitRoomSafePure
