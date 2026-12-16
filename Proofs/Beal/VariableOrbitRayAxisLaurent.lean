module

public import Proofs.Beal.VariableOrbitRayOrbitSum
import Mathlib.Tactic

/-! # The general axis weight as a short Laurent polynomial

For q congruent to ±r modulo p the extra axis factor is the product of
two geometric sums of length r. Translate the odd coefficients by every
difference of indices from those two sums.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayAxisLaurent
open Finset VariableOrbitRayOrbitSum
open VariableOrbitRayWildAxis (delta ray delta_unit map_delta)
open VariableOrbitRayFourier (oddPart residue)
noncomputable section
set_option maxHeartbeats 1000000

variable {p q r : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] {w : K}

def short (q r : ℕ) (p : ℕ) : Prop := (q:ZMod p)=r ∨ (q:ZMod p)= -(r:ZMod p)
def F (x : ZMod p) : ℤ := (x.val:ℤ)-(-x).val
def weight (r : ℕ) (x : ZMod p) : ℤ :=
  ∑ a ∈ range r, ∑ b ∈ range r, F (x-((a:ZMod p)-(b:ZMod p)))

theorem shifted (hw : w^p=1) (x y : ZMod p) :
    phase w (x-y)=phase w x*(phase w y)⁻¹ := by
  have neg : phase w (-y)=(phase w y)⁻¹ := eq_inv_of_mul_eq_one_left (by
    rw [←add hw]
    simp [phase])
  rw [sub_eq_add_neg,add hw,neg]

theorem cast_phase (hw : w^p=1) (a : ℕ) : phase w (a:ZMod p) = w^a := by
  rw [phase,ZMod.val_natCast,←pow_eq_pow_mod _ hw]

omit hq in
theorem reduce_delta (hw : w^p=1) (hr : short q r p) :
    delta (w^q)=delta (w^r) := by
  rw [←cast_phase hw,←cast_phase hw]
  rcases hr with h|h
  · rw [h]
  · rw [h,←zero_sub,shifted hw]
    simp only [phase,ZMod.val_zero,pow_zero,one_mul,delta,inv_inv,add_comm]

private theorem product {a : K} (ha : a≠0) : delta a=(a-1)*(a⁻¹-1) := by
  rw [delta,mul_sub,sub_mul,mul_inv_cancel₀ ha]
  ring

variable [Algebra (ZMod q) K]
local notation "Q" => ZMod q
local notation "ι" => algebraMap (ZMod q) K

theorem factor (hw : IsPrimitiveRoot w p) (hr : short q r p) :
    (∑ a ∈ range r, w^a) * (∑ b ∈ range r, (w⁻¹)^b) = delta w^(q-1) := by
  have : CharP K q := charP_of_injective_ringHom (algebraMap Q K).injective q
  have hqpow : delta w^q=delta (w^q) := map_delta (frobenius K q) w
  have nw := hw.ne_zero hp.out.ne_zero
  apply mul_left_cancel₀ (delta_unit hw hp.out.one_lt)
  rw [←pow_succ',Nat.sub_add_cancel hq.out.one_lt.le,hqpow,reduce_delta hw.pow_eq_one hr,
    product nw,product (pow_ne_zero r nw),mul_mul_mul_comm,mul_geom_sum,mul_geom_sum,inv_pow]

include hq in
theorem translate (hw : IsPrimitiveRoot w p) (u a : ZMod p) :
    ∑ i : ZMod p, (F (i-a):K) * phase w (u*i) = (-(p:K)*ray (phase w u)) * phase w (u*a) := by
  rw [←row (q:=q) hw,sum_mul,← Equiv.sum_comp (Equiv.addRight a)]
  refine sum_congr rfl fun i _ => ?_
  simp only [Equiv.coe_addRight,add_sub_cancel_right,mul_add,add hw.pow_eq_one,F,
    Int.cast_sub,Int.cast_natCast,oddPart,residue,map_sub,map_natCast,mul_assoc]

theorem transform (hw : IsPrimitiveRoot w p) (hr : short q r p) (u : ZMod p) :
    ∑ i : ZMod p, (weight r i:K) * phase w (u*i) =
      -(p:K)*(delta (phase w u)^(q-1)*ray (phase w u)) := by
  simp only [weight,Int.cast_sum,sum_mul]
  rw [sum_comm]
  have inner (a : ℕ) :
      (∑ i : ZMod p, ∑ b ∈ range r, (F (i-((a:ZMod p)-(b:ZMod p))):K) * phase w (u*i)) =
      ∑ b ∈ range r, (-(p:K)*ray (phase w u))*phase w (u*((a:ZMod p)-(b:ZMod p))) := by
    rw [sum_comm]
    exact sum_congr rfl fun b _ => translate (q:=q) hw _ _
  simp_rw [inner]
  by_cases n : u=0
  · simp [n,phase,ray]
  have prim := primitive hw n
  simp only [mul hw.pow_eq_one u,shifted prim.pow_eq_one,cast_phase prim.pow_eq_one,←inv_pow,
    ←mul_sum,←sum_mul]
  rw [factor prim hr]
  ring

#print axioms factor
#print axioms transform
end
end Proofs.Beal.VariableOrbitRayAxisLaurent
