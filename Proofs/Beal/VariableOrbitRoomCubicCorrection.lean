module

public import Proofs.Beal.VariableOrbitRoomCubicVector
import Mathlib.Tactic

/-! # Lifting the four possible odd terms of the correction -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicCorrection
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open Polynomial Finset VariableCusp

variable {K R : Type*} [Field K] [CommRing R] {π : R →+* K} {q g : ℕ}

theorem lift (hg : 2*g+1=q) (surj : Function.Surjective π) (Z : K)
    {S : K[X]} (short : S.natDegree < 4) :
    ∃ B : R[X], Shape q (2*g+8) 0 B ∧ red π B = C Z * X * S.comp (X^2) := by
  choose c hc using fun j : ℕ => surj (Z*S.coeff j)
  have fit (n : ℕ) (le : n ≤ 4) :
      Fits (2*g+8) q (∑ j ∈ range n, C (c j)*X^(2*j+1)) := by
    induction n with
    | zero => simpa using (fits_zero (2*g+8) q (R:=R))
    | succ n ih =>
      rw [sum_range_succ]
      exact (ih (by omega)).add (fits_term _ _ _ _ (by omega) (by omega))
  refine ⟨_,⟨fits_zero _ _,fit 4 le_rfl⟩,?_⟩
  rw [map_sum,VariableOrbitRoomCubicVector.expand S short,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [map_mul,red_C,map_pow,red_X,hc,map_mul,pow_succ]
  ring

#print axioms lift

end
end Proofs.Beal.VariableOrbitRoomCubicCorrection
