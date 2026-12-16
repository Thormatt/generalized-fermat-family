module

public import Proofs.Beal.VariableOrbitShiftRealCoefficient
import Mathlib.Tactic

/-! # The mixed row recurrence on arbitrary functions of a Galois orbit -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftRealAction
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset hiding convolution
open VariableOrbitCompositeProjection (pair crt)
open VariableOrbitCompositeMixed (lower)
open VariableOrbitUniversalCut (scale label)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "U" => (ZMod p)ˣ
local notation "V" => (ZMod q)ˣ
local notation "W" => (ZMod (p*q))ˣ

open VariableOrbitShiftRealCoefficient (C correction)
open VariableOrbitBernoulliFinite (row)
open VariableOrbitProgressionConvolution (pack coeff_pack convolution)

def D (f : U → Q) (b : U) : Q := (row p q (q-1)*pack f).coeff b

theorem translated (f : U → Q) (k b : U) :
    (∑ i : U, (row p q (q-1)).coeff (k*i) * f (i⁻¹*b)) = D f (k*b) := by
  rw [D,convolution,←Equiv.sum_comp (Equiv.mulLeft k) (fun i : U =>
    (row p q (q-1)).coeff i * (pack f).coeff (i⁻¹*(k*b)))]
  apply sum_congr rfl
  intro i _
  change _ = (row p q (q-1)).coeff (k*i) * (pack f).coeff ((k*i)⁻¹*(k*b))
  rw [coeff_pack,mul_inv_rev,mul_assoc i⁻¹,inv_mul_cancel_left]

theorem sum_translate (f : U → Q) (b : U) :
    (∑ i : U, f (i⁻¹*b)) = ∑ i : U, f i := by
  exact Equiv.sum_comp ((Equiv.inv U).trans (Equiv.mulRight b)) f

theorem recurrence (h : p≠q) (odd : Odd q) (f : U → Q) (norm : ∑ i, f i=0)
    {k l : U} (adj : (l:P)=1+k) (b : U)
    (kill : ∑ i : U, C h k i * f (i⁻¹*b)=0) :
    2*D f (l*b)=D f (k*b)+D f b := by
  have z : (∑ i : U, (row p q (q-1)).coeff i * f (i⁻¹*b)) = D f b := by
    simpa only [one_mul] using translated f 1 b
  simp only [VariableOrbitShiftRealCoefficient.formula h odd adj,sub_mul,
    mul_assoc,sum_sub_distrib,←mul_sum,translated,z,sum_translate,norm,mul_zero,
    sub_zero] at kill
  linear_combination kill

#print axioms translated
#print axioms recurrence

end
end Proofs.Beal.VariableOrbitShiftRealAction
