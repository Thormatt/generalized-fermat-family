module

public import Proofs.Beal.VariableOrbitRayAxisOrbit
public import Proofs.Beal.VariableOrbitRayOddConvolution
import Mathlib.Tactic

/-! # Integral weighted rows and their additive Fourier transform -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayAxisRows
open Finset
open VariableOrbitRayOrbitSum (phase add)
open VariableOrbitRayAxisLaurent (short)
open VariableOrbitRayAxisOrbit (vector traced)
open VariableOrbitRayFourier (residue)
noncomputable section
set_option maxHeartbeats 1050000

variable {p q r : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] {w : K}

def row (p : ℕ) [Fact p.Prime] (r d : ℕ) (a b : ZMod p) : ℤ :=
  ∑ i : ZMod p, (i.val:ℤ) * vector r d a (b/i)

def transform (w : K) (f : ZMod p → ℤ) (b : ZMod p) :=
  ∑ z : ZMod p, (f z:K)*phase w (b*z)

theorem inversion (hw : IsPrimitiveRoot w p) (f : ZMod p → ℤ) (a : ZMod p) :
    (∑ b : ZMod p, transform w f b * phase w (b*(-a))) = (f a:K) * (p:K) := by
  simp only [transform,sum_mul,mul_assoc,←add hw.pow_eq_one,←mul_add,←sub_eq_add_neg]
  rw [sum_comm]
  simp_rw [←mul_sum,VariableOrbitRayOddConvolution.orthogonal hw,sub_eq_zero]
  simp

theorem reindex (w : K) (a u : ZMod p) (r d : ℕ) :
    transform w (row p r d a) u =
      ∑ i : ZMod p, (i.val:K) * transform w (vector r d a) (u*i) := by
  simp only [transform,row,Int.cast_sum,Int.cast_mul,Int.cast_natCast,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i=0
  · simp [hi]
  rw [← Equiv.sum_comp (Equiv.mulRight₀ i hi)]
  refine sum_congr rfl fun b _ => ?_
  simp only [Equiv.mulRight₀_apply,mul_div_cancel_right₀ _ hi,mul_assoc]
  rw [mul_comm b i]

variable [Finite K] [Algebra (ZMod q) K]

theorem formula (hw : IsPrimitiveRoot w p) (hr : short q r p) (u : ZMod p) :
    transform w (row p r (Module.finrank (ZMod q) K) (q:ZMod p)) u =
      -(p:K)*algebraMap (ZMod q) K (∑ i : ZMod p, residue q i*traced q w (u*i)) := by
  rw [reindex,map_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [transform,VariableOrbitRayAxisOrbit.trace hw hr,residue,map_mul,map_natCast,
    mul_left_comm]

#print axioms inversion
#print axioms reindex
#print axioms formula
end
end Proofs.Beal.VariableOrbitRayAxisRows
