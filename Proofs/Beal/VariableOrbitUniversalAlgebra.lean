module

public import Proofs.Beal.VariableOrbitUniversalRows
public import Proofs.Beal.VariableOrbitUniversalDigits
public import Proofs.Beal.VariableOrbitProgressionConvolution
import Mathlib.Tactic

/-! # Complementary Jacobi projections for distinct conductors -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitUniversalAlgebra
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset MonoidAlgebra
open VariableOrbitProgressionConvolution (R pack z coeff_pack convolution)
open VariableOrbitUniversalCut (label)
open VariableOrbitUniversalRows (partialSum)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "U" => (ZMod p)ˣ
local notation "F" => ZMod q

section
variable (p q)

def A : R p q := pack fun i => 2*((i:ZMod p).val:F)-(p:F)
def B (t : ℕ) : R p q :=
  pack fun i => 2*(-(p:F))^(q-1-t)*partialSum q (q-1-t) (label p q (i:ZMod p).val).val
def C : R p q := pack fun i => VariableOrbitUniversalDigits.C q (i:ZMod p)
def T : R p q := pack fun _ => ((p:F)-1)⁻¹
def P : R p q := 1+z p q-2*T p q

end

theorem sum_T (f : R p q) (j : U) : (f*T p q).coeff j = (∑ i, f.coeff i)*((p:F)-1)⁻¹ := by
  simp only [convolution,T,coeff_pack,sum_mul]

theorem coeff_P (j : U) :
    (P p q).coeff j =
      ((if j=1 then 1 else 0) + (if j= -1 then 1 else 0)) - 2*((p:F)-1)⁻¹ := by
  simp only [P,z,two_mul,one_def,coeff_sub,coeff_add,coeff_single,Finsupp.sub_apply,
    Finsupp.add_apply,Finsupp.single_apply,T,coeff_pack]
  simp only [eq_comm (a:=j)]

theorem z_T : z p q*T p q=T p q := by
  apply MonoidAlgebra.ext
  ext j
  rw [z,coeff_single_mul_apply,T,coeff_pack,coeff_pack,one_mul]

theorem T_sq (cls : (p:F)≠1) : T p q*T p q=T p q := by
  apply MonoidAlgebra.ext
  ext j
  rw [sum_T]
  simp only [T,coeff_pack,sum_const,card_univ,nsmul_eq_mul,ZMod.card_units]
  rw [Nat.cast_sub hp.out.one_le,Nat.cast_one,mul_inv_cancel₀ (sub_ne_zero.mpr cls),one_mul]

theorem z_A : z p q*A p q= -A p q := by
  apply MonoidAlgebra.ext
  ext j
  let _ : NeZero (j:ZMod p) := ⟨j.ne_zero⟩
  rw [z,coeff_single_mul_apply,inv_neg,inv_one,neg_one_mul,A,coeff_neg,
    Finsupp.neg_apply,coeff_pack,coeff_pack,one_mul,Units.val_neg,ZMod.val_neg_of_ne_zero,
    Nat.cast_sub (j:ZMod p).val_lt.le]
  ring

theorem z_C (ne : p≠q) (odd : Odd q) : z p q*C p q=C p q := by
  apply MonoidAlgebra.ext
  ext j
  rw [z,coeff_single_mul_apply,inv_neg,inv_one,neg_one_mul,C,coeff_pack,coeff_pack,one_mul,
    Units.val_neg]
  exact VariableOrbitUniversalDigits.even ne odd (j:ZMod p)

#print axioms T_sq
#print axioms z_A
#print axioms z_C

end
end Proofs.Beal.VariableOrbitUniversalAlgebra
