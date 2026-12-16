module

public import Proofs.Beal.VariableOrbitRankInfinityFour
import Mathlib.Tactic

/-! # Exact displacement of the ordinate and the paired power at the common reference -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinityLinear
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitRankProduct (δ Y Z)
open VariableOrbitRankCross (cross)
variable {K : Type*} [Field K] {g q : ℕ}
set_option maxHeartbeats 1800000
open VariableOrbitRankInfinityRatios (edge)
open VariableOrbitRankInfinityPoint (scale beta ref ordinate)
variable {p : ℕ} [hp : Fact p.Prime] {x y z j k l : K}

variable {C U V W v : K}

def step (C t : K) := (2*C-1)+C*(1-C)*t

theorem product (linear : W=C*U+(1-C)*V) (nz : W≠0) :
    U*V/W^2 = 1-((U-V)/W)*step C ((U-V)/W) := by
  unfold step
  field_simp
  rw [linear]
  ring

theorem quotient (linear : W=C*U+(1-C)*V) (nz : W≠0) :
    C*U/W=C+C*(1-C)*((U-V)/W) := by
  field_simp
  rw [linear]
  ring

theorem shift (g : ℕ) (linear : W=C*U+(1-C)*V) (nz : W≠0) (t : 2*C-1≠0) :
    ordinate g C U W =
      ref g C * (1-2*(-(C*(1-C))*((U-V)/W)/(2*C-1))) := by
  unfold ordinate VariableOrbitRankInfinityPoint.ratio ref beta
  rw [quotient linear nz]
  by_cases two : (2:K)=0
  · simp [two]
  field_simp
  ring

theorem difference (D S : K)
    (hx : x ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
    (ja : δ j ≠ δ x) (ka : δ k ≠ δ x) (sq : x^2≠1) :
    Z D S x j-Z D S x k =
    S*Y D S (x^2)*(VariableOrbitRankProduct.R x j-VariableOrbitRankProduct.R x k) := by
  rw [VariableOrbitRankProduct.affine D S x j hx hj ja sq,
    VariableOrbitRankProduct.affine D S x k hx hk ka sq]
  unfold Y
  ring

#print axioms product
#print axioms shift
#print axioms difference

end
end Proofs.Beal.VariableOrbitRankInfinityLinear
