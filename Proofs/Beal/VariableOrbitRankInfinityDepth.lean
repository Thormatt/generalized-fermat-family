module

public import Proofs.Beal.VariableOrbitRankInfinityLinear
import Mathlib.Tactic

/-! # Factor the full depth from both coordinates before passing to a residue field -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinityDepth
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

open VariableOrbitRankProduct (R r)
open VariableOrbitRankInfinityLinear (step)
variable {D S N C W v : K}

def leading (D S N x j k l : K) : K :=
  N*Y D S (x^2)*(R x j-R x k) / Z D S x l

def displacement (C e u : K) := u * step C (e*u) / scale C

def shift (C e u : K) := -(C*(1-C))*(e*u)/(2*C-1)

theorem exact_pair {e U V u : K} (wp : W≠0) (sd : scale C≠0)
    (t : 2*C-1≠0) (linear : W=C*U+(1-C)*V) (diff : (U-V)/W=e*u)
    (pow : v^q=U*V/W^2) (g : ℕ) :
    v^q=1-scale C*e*displacement C e u ∧
    ordinate g C U W=ref g C*(1-2*shift C e u) := by
  constructor
  · rw [pow,VariableOrbitRankInfinityLinear.product linear wp,diff,displacement]
    field_simp
  · rw [VariableOrbitRankInfinityLinear.shift g linear wp t,diff,shift]

theorem factor (g : ℕ) (e : K) (div : S=e*N)
    (hx : x ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) (hl : l ≠ 0)
    (ja : δ j ≠ δ x) (ka : δ k ≠ δ x) (la : δ l ≠ δ x)
    (jk : δ j ≠ δ k) (sq : x^2 ≠ 1) (two : (2:K) ≠ 0)
    (r : C=cross (δ x) (δ j) (δ k) (δ l))
    (sd : scale C≠0) (t : 2*C-1≠0) (nz : Z D S x l≠0)
    (pow : v^q=Z D S x j*Z D S x k/(Z D S x l)^2) :
    v^q=1-scale C*e*displacement C e (leading D S N x j k l) ∧
    ordinate g C (Z D S x j) (Z D S x l)=ref g C*(1-2*shift C e (leading D S N x j k l)) := by
  refine exact_pair nz sd t ?_ ?_ pow _
  · rw [r]
    exact VariableOrbitRankProduct.interpolate _ _ _ _ _ _ hx hj hk hl ja ka la jk sq two
  rw [VariableOrbitRankInfinityLinear.difference _ _ hx hj hk ja ka sq,div,leading]
  ring

#print axioms factor

end
end Proofs.Beal.VariableOrbitRankInfinityDepth
