module

public import Proofs.Beal.VariableOrbitProjectKernel
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-! # Negative division in the presence of a fixed correction

Projection removes the fixed correction at the price of doubling the
class. The orbit relation supplies a lift of the qth power in the same
norm kernel. Combining the two lifts requires only coprimality with two.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectNegative
open Finset VariableOrbitProjectKernel
open VariableSplitThirdChain (D D_apply)
noncomputable section

variable {J : Type*} [CommGroup J] {q d : ℕ} {ρ j : J →* J}

/-- Products of partial orbits lift the qth power without leaving the
kernel of the second norm. -/
theorem power (comm : Function.Commute ρ j) {X : J}
    (orbit : ∏ i ∈ range q, ρ^[i] X = 1) (neg : norm j d X = 1) :
    ∃ y, norm j d y = 1 ∧ D ρ y = X^q := by
  refine ⟨∏ i ∈ range q, norm ρ i X,?_,?_⟩
  · rw [map_prod]
    apply prod_eq_one
    intro i _
    rw [compatible (compatible comm d).symm i X,neg,map_one]
  have each (i : ℕ) : D ρ (norm ρ i X) = X / ρ^[i] X := by
    rw [compatible (commute (Function.Commute.refl ρ)) i X,D_apply,telescope]
  simp only [map_prod,each,prod_div_distrib,orbit,prod_const,card_range,div_one]

/-- Division up to a fixed factor induces exact division on the negative part. -/
theorem lift (c : Cyclic q 2 ρ j) (orbit : ∀ x, ∏ i ∈ range q, ρ^[i] x = 1)
    {X W T : J} (neg : norm j 2 X = 1) (fixed : j T = T) (eq : D ρ W = X*T) :
    ∃ y, norm j 2 y = 1 ∧ D ρ y = X := by
  obtain ⟨v,nv,dv⟩ := power c.comm (orbit X) neg
  have jx : j X = X⁻¹ := by
    rw [step,step,zero,mul_one] at neg
    exact eq_inv_of_mul_eq_one_right neg
  have square : D ρ (W/j W) = X^2 := by
    rw [map_div,commute c.comm W,eq,map_mul,jx,fixed,sq,mul_div_mul_right_eq_div,div_inv_eq_mul]
  obtain ⟨m,hm⟩ := c.cop.odd_of_right
  refine ⟨v/(W/j W)^m,by rw [map_div,map_pow,c.project,nv,one_pow,div_one],?_⟩
  rw [map_div,map_pow,dv,square,hm,pow_succ',pow_mul,mul_div_cancel_right]

#print axioms power
#print axioms lift
end
end Proofs.Beal.VariableOrbitProjectNegative
