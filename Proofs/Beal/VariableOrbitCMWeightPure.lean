module

public import Proofs.Beal.VariableOrbitCMWeightFiber
import Mathlib.Tactic

/-! # Weight zero isolates the original quadratic character at p -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMWeightPure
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

open VariableOrbitCMWeightFiber (W value projected crt)
open VariableOrbitCMPure (s)
open VariableOrbitCMProjection (H)
variable (h : Range p q)

theorem average (v : H p q) :
    (∑ u : U, (t q (u / v.val):R) * W p q 0 u) = value p q 0 (t q) := by
  have ker : ZMod.unitsMap (dvd_mul_right p q) v.val = 1 := v.property
  have one : W p q 0 v.val = 1 := by
    simp [W,ker]
  symm
  refine Fintype.sum_bijective _ (Group.mulRight_bijective v.val) _ _ ?_
  intro u
  rw [map_mul,one,mul_one,mul_div_cancel_right]

include h in
theorem pure_part : value p q 0 (x p q) = value p q 0 (s p) := by
  have av : (∑ u : U, ((∑ v : H p q, t q (u / v.val):ℤ):R) * W p q 0 u)
      = ((q:R)-1) * value p q 0 (t q) := by
    simp only [Int.cast_sum,sum_mul]
    rw [sum_comm]
    simp only [average,sum_const,card_univ,← Nat.card_eq_fintype_card,
      VariableOrbitCMPure.size h,nsmul_eq_mul,Nat.cast_sub hq.out.one_le,Nat.cast_one]
  unfold value at *
  simp only [x,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_one,
    add_mul,sub_mul,mul_assoc,sum_add_distrib,sum_sub_distrib,←mul_sum]
  rw [av,sub_mul,sub_self,zero_add]

theorem to_range {F : Type*} [AddCommMonoid F] {N : ℕ} [NeZero N] (f : ℕ → F) :
    (∑ z : ZMod N, f z.val) = ∑ n ∈ range N, f n := by
  rw [←(ZMod.finEquiv N).toEquiv.sum_comp (fun x => f x.val),←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  congr 1
  cases N with
  | zero => exact Fin.elim0 i
  | succ n => rfl

include h in
theorem evaluate : value p q 0 (s p) =
    ((q:R)-1) * ∑ n ∈ range p, (n:R)*(legendreSym p (n:ℤ):R) := by
  have drop : (∑ a : (ZMod p)ˣ, (a.val.val:R)*((quadraticChar (ZMod p) a:ℤ):R)) =
      ∑ n ∈ range p, (n:R)*(legendreSym p (n:ℤ):R) := by
    rw [← to_range (N:=p) (fun n => (n:R)*(legendreSym p (n:ℤ):R))]
    apply Fintype.sum_of_injective (fun a : (ZMod p)ˣ => (a:ZMod p)) Units.val_injective
    · intro a out
      have ha : a = 0 := by
        by_contra ne
        exact out ⟨Units.mk0 a ne,rfl⟩
      rw [ha,ZMod.val_zero,Nat.cast_zero,zero_mul]
    · intro a
      rw [legendreSym,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [← drop,value,←Equiv.sum_comp (pair h.ne.symm).toEquiv,
    Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro a _
  change (∑ b : (ZMod q)ˣ, (s p (pair h.ne.symm (a,b)):R) *
    W p q 0 (pair h.ne.symm (a,b))) = _
  have he (b : (ZMod q)ˣ) : s p (pair h.ne.symm (a,b)) = a.val.val := by
    have eq := congrArg ZMod.val (spec h.ne.symm a b).1
    rw [ZMod.val_natCast] at eq
    exact congrArg (Nat.cast : ℕ → ℤ) eq
  simp only [he,Int.cast_natCast,crt h,pow_zero,mul_one,sum_const,card_univ,
    ZMod.card_units,nsmul_eq_mul,Nat.cast_sub hq.out.one_le,Nat.cast_one]

theorem pure (three : p%4=3) :
    total h 0 = 4*((q:R)-1) * ∑ n ∈ range p, (n:R)*(legendreSym p (n:ℤ):R) := by
  rw [projected h three (by exact ⟨0,rfl⟩ : Even 0),pure_part h,evaluate h,mul_assoc]


#print axioms pure

end
end Proofs.Beal.VariableOrbitCMWeightPure
