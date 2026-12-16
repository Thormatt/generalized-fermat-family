module

public import Proofs.Beal.VariableOrbitBridgeGram
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic

/-! # Fourier energy on a prime field -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBridgeParseval
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open scoped ComplexConjugate
variable {p : ℕ} [Fact p.Prime]
local notation "P" => ZMod p

def transform (f : P → ℝ) (a : P) : ℂ := ∑ x : P, (f x:ℂ)*ZMod.stdAddChar (a*x)

theorem orthogonal (x y : P) :
    ∑ a : P, ZMod.stdAddChar (a*x) * conj (ZMod.stdAddChar (a*y)) =
      if x=y then (p:ℂ) else 0 := by
  have pos : 0 < ringChar P := by rw [ringChar.eq P p]; exact NeZero.pos p
  have eq (a : P) : ZMod.stdAddChar (a*x) * conj (ZMod.stdAddChar (a*y)) =
      ZMod.stdAddChar (a*(x-y)) := by
    rw [AddChar.starComp_apply pos,AddChar.inv_apply,← AddChar.map_add_eq_mul,
      mul_sub,sub_eq_add_neg]
  simp only [eq,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p),sub_eq_zero,ZMod.card]
  split <;> simp

theorem energy (f : P → ℝ) :
    ∑ a : P, ‖transform f a‖^2 = p * ∑ x : P, f x^2 := by
  apply Complex.ofReal_injective
  rw [VariableOrbitBridgeGram.energy,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.ofReal_sum]
  simp only [transform,map_sum,sum_mul_sum]
  rw [sum_comm]
  rw [mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  have eq (y : P) : (∑ a : P, ((f x:ℂ)*ZMod.stdAddChar (a*x)) *
      conj ((f y:ℂ)*ZMod.stdAddChar (a*y))) =
      (f x:ℂ)*f y * (if x=y then (p:ℂ) else 0) := by
    rw [← orthogonal,mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [map_mul (starRingEnd ℂ),Complex.conj_ofReal]
    ring
  simp only [eq,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true,Complex.ofReal_pow]
  ring

def frequency (p a : ℕ) := VariableOrbitBridgeGeometric.z (p,a)

theorem phase (a n : ℕ) :
    frequency p a ^ n = ZMod.stdAddChar (N:=p) ((a:ZMod p)*(n:ZMod p)) := by
  rw [mul_comm,← nsmul_eq_mul,AddChar.map_nsmul_eq_pow]
  congr 1
  rw [ZMod.stdAddChar_apply,ZMod.toCircle_natCast]
  unfold frequency VariableOrbitBridgeGeometric.z VariableOrbitBridgeGeometric.wave
  push_cast
  ring

theorem range_sum (f : P → ℝ) : ∑ a ∈ range p, f a = ∑ a : P, f a := by
  apply sum_nbij' (fun a : ℕ => (a:P)) ZMod.val
  · simp
  · intro a _
    exact mem_range.mpr (ZMod.val_lt a)
  · intro a ha
    exact ZMod.val_natCast_of_lt (mem_range.mp ha)
  · intro a _
    exact ZMod.natCast_zmod_val _
  · intros
    rfl

#print axioms energy
#print axioms phase
#print axioms range_sum

end
end Proofs.Beal.VariableOrbitBridgeParseval
