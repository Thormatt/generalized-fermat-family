module

public import Proofs.Beal.VariableOrbitUniversalProduct
import Mathlib.Tactic

/-! # Divided Bernoulli rows as finite sums at every conductor residue -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBernoulliFinite
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset MonoidAlgebra
open VariableOrbitProgressionConvolution (R M z pack coeff_pack two_unit two_ne)
open VariableOrbitUniversalCut (label prime_ne)
open VariableOrbitUniversalRows (partialSum)
open VariableOrbitUniversalAlgebra (A B C P)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "U" => (ZMod p)ˣ
local notation "F" => ZMod q

/-- The finite expression for the divided Bernoulli polynomial
with its constant term removed. -/
def divided (n : ℕ) (x : F) : F :=
  -(∑ k ∈ Ico 1 ((-x).val+1), (-(k:F))^(n-1))

section
variable (p q)
def row (n : ℕ) : R p q := pack (p:=p) (q:=q)
  fun i : U => (p:F)^(n-1)*divided (q:=q) n (((i:ZMod p).val:F)/(p:F))
end

theorem first (x : F) : divided 1 x=x := by
  simp only [divided,Nat.sub_self,pow_zero,sum_const,Nat.card_Ico,Nat.add_sub_cancel,
    nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val,neg_neg]

theorem formula (n : ℕ) (x : F) :
    divided n x = -((-1:F)^(n-1)*partialSum q (n-1) (-x).val) := by
  rw [divided,partialSum,mul_sum]
  simp only [←mul_pow,neg_one_mul]

theorem coordinate (i : U) (n : ℕ) :
    (row p q n).coeff i =
      -((-(p:F))^(n-1)*partialSum q (n-1) (label p q (i:ZMod p).val).val) := by
  rw [row,coeff_pack,formula,label,div_eq_inv_mul,neg_mul]
  rw [mul_neg,←mul_assoc,←mul_pow,mul_neg_one]

theorem one (i : U) :
    (row p q 1).coeff i=((i:ZMod p).val:F)/p := by
  rw [row,coeff_pack,first,Nat.sub_self,pow_zero,one_mul]

#print axioms first
#print axioms coordinate
#print axioms one

end
end Proofs.Beal.VariableOrbitBernoulliFinite
