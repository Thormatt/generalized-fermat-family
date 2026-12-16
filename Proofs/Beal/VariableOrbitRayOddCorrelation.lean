module

public import Proofs.Beal.VariableOrbitRayOddSaturation
import Mathlib.Tactic

/-! # Exact arithmetic correlation for the infinity trace -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayOddCorrelation
open Finset MonoidAlgebra
open VariableOrbitRayReduced (table)
open VariableOrbitRayOrbitSum (orbit)
open VariableOrbitRayFourier (residue)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {p q d : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "P" => ZMod p
local notation "Q" => ZMod q

def corr (q d : ℕ) (y : P) : ZMod q :=
  ∑ i : P, residue q i * orbit q d (y/i)

theorem slice (f : P → Q) (x y : P) :
    (single x (residue q x) * table f).coeff y=residue q x*f (y/x) := by
  by_cases nx : x=0
  · simp [nx,residue]
  simp only [table,mul_sum,single_mul_single,coeff_sum,Finsupp.finsetSum_apply,
    coeff_single,Finsupp.single_apply]
  simp [mul_comm x,←eq_div_iff nx]

theorem arithmetic (y : P) :
    (table (residue q : P → Q) * table (orbit q d)).coeff y=corr q d y := by
  rw [table,sum_mul,coeff_sum,Finsupp.finsetSum_apply,corr]
  exact sum_congr rfl fun _ _ => slice _ _ _

theorem zero :
    table (residue q : P → Q) * table (orbit q d)=0 ↔ ∀ y : P, corr q d y=0 := by
  constructor
  · intro h y
    rw [←arithmetic,h]
    rfl
  · intro h
    apply MonoidAlgebra.ext
    ext y
    rw [arithmetic,h]
    rfl

theorem origin : corr q d (0:P)=0 := by
  simp [corr,orbit,VariableOrbitRayFourier.oddPart,residue]

#print axioms slice
#print axioms arithmetic
#print axioms zero
#print axioms origin
end
end Proofs.Beal.VariableOrbitRayOddCorrelation
