module

public import Proofs.Beal.VariableOrbitCMOddProduct
import Mathlib.Tactic

/-! # The odd primitive first Bernoulli product -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMOddValues
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8500

open NumberField
open Finset DirichletCharacter
open VariableAwayFields (Range residue residue_spec residue_square)
open VariableOrbitZeta (Character primitiveL)
open VariableOrbitCMSelection (selected)
open VariableOrbitParity (primitiveBernoulli oddChars)
open scoped Classical

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (h : Range p q)

open SeventeenParityValues (firstBernoulli odd_norm)
open scoped ComplexConjugate

private theorem inverse {N : ℕ} [NeZero N] (ψ : Character N) :
    firstBernoulli ψ⁻¹ = conj (firstBernoulli ψ) := by
  rw [firstBernoulli,firstBernoulli,map_div₀,map_sum,map_natCast]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [map_mul,map_natCast,←MulChar.star_apply']
  rfl

theorem value {χ : Character (p*q)} (sel : χ ∈ selected h) :
    Real.sqrt χ.conductor * ‖primitiveL χ 1‖ = Real.pi * ‖primitiveBernoulli χ‖ := by
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have sign := ((VariableOrbitCMSelection.mem h χ).mp sel).2
  have prim : χ.primitiveCharacter (-1) = χ (-1) := by
    simpa only [Int.cast_neg,Int.cast_one] using
      χ.primitiveCharacter_apply_of_isCoprime (a:=(-1:ℤ)) ⟨-1,0,by norm_num⟩
  have parity : χ.primitiveCharacter⁻¹.Odd := by
    change χ.primitiveCharacter⁻¹ (-1) = -1
    rw [MulChar.inv_apply_eq_inv',prim,sign,inv_neg,inv_one]
  have nz : χ ≠ 1 := fun e => χ.not_even_and_odd ⟨e ▸ even_one,sign⟩
  have eq := odd_norm (fun e => nz (eq_one_iff_conductor_eq_one.mpr e))
    χ.primitiveCharacter_isPrimitive.inv parity
  rw [inv_inv,inverse,RCLike.norm_conj] at eq
  exact eq

variable [ho : Fact (Odd q)]
include ho

theorem scaled :
    Real.sqrt ((∏ χ ∈ selected h, χ.conductor : ℕ) : ℝ) *
      (∏ χ ∈ selected h, ‖primitiveL χ 1‖) =
    Real.pi^((p-1)*(q-1)/4) * ∏ χ ∈ selected h, ‖primitiveBernoulli χ‖ := by
  rw [Nat.cast_prod,Real.sqrt_prod _ (fun _ _ => by positivity),
    ←VariableOrbitCMOddCard.card h,←prod_const,←prod_mul_distrib,←prod_mul_distrib]
  exact prod_congr rfl fun _ sel => value h sel

theorem formula :
    (Real.pi^((p-1)*(q-1)/4))⁻¹ * Real.sqrt ((∏ χ ∈ selected h, χ.conductor : ℕ) : ℝ) *
      (∏ χ ∈ selected h, ‖primitiveL χ 1‖) =
    ∏ χ ∈ selected h, ‖primitiveBernoulli χ‖ := by
  rw [mul_assoc,scaled,inv_mul_cancel_left₀ (pow_ne_zero _ Real.pi_ne_zero)]

#print axioms value
#print axioms scaled
#print axioms formula

end
end Proofs.Beal.VariableOrbitCMOddValues
