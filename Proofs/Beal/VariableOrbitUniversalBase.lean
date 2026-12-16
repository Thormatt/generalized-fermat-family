module

public import Proofs.Beal.VariableOrbitUniversalAlgebra
public import Proofs.Beal.VariableOrbitProgressionBase
import Mathlib.Tactic

/-! # Ordinary Jacobi certificates for arbitrary conductor residues -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitUniversalBase
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open MonoidAlgebra
open VariableOrbitProgressionConvolution (M z coeff_pack two_unit)
open VariableOrbitUniversalAlgebra (A)
open VariableOrbitProgressionBase (read write raw table read_write twice)
open VariableOrbitJacobiLinear (Certificate)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "F" => ZMod q
local notation "U" => (ZMod p)ˣ

theorem contrast : M p q * raw p q = A p q := by
  apply MonoidAlgebra.ext
  ext i
  let _ : NeZero (i:ZMod p) := ⟨i.ne_zero⟩
  rw [M,sub_mul,one_mul,z,coeff_sub,Finsupp.sub_apply,coeff_single_mul_apply,inv_neg,inv_one,
    neg_one_mul,one_mul,raw,A,coeff_pack,coeff_pack,coeff_pack,Units.val_neg,
    ZMod.val_neg_of_ne_zero _,Nat.cast_sub (i:ZMod p).val_lt.le]
  ring

theorem criterion (odd : Odd q) :
    (∃ L, Certificate q (-1:U) L) ↔ A p q ∣ M p q := by
  constructor
  · rintro ⟨L,ht⟩
    have two := two_unit p odd
    apply (two.dvd_mul_right).mp
    apply (two.dvd_mul_right).mp
    refine ⟨-read p q L,?_⟩
    rw [mul_neg,←contrast,mul_assoc _ (raw p q),(table L).mp ht,mul_neg,mul_add,twice]
    ring
  · rintro ⟨f,eq⟩
    refine ⟨write (-(M p q*f+M p q*f)),(table _).mpr ?_⟩
    rw [read_write,mul_neg,mul_add,←mul_assoc,mul_comm (raw p q),contrast,←eq]

#print axioms contrast
#print axioms criterion

end
end Proofs.Beal.VariableOrbitUniversalBase
