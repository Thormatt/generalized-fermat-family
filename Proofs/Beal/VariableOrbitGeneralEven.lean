module

public import Proofs.Beal.VariableOrbitUniversalAlgebra
public import Proofs.Beal.VariableOrbitSafeEven
import Mathlib.Tactic

/-! # Full order on the half conductor gives the real divisibility for any residue -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitGeneralEven
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset MonoidAlgebra VariableOrbitUniversalAlgebra
open VariableOrbitProgressionConvolution (R z z_sq coeff_pack two_unit)
open VariableOrbitSafeField VariableOrbitSafeParity
variable {p q r : ℕ} [hp : Fact p.Prime] [hr : Fact r.Prime] [hq : Fact q.Prime]
    (safe : p=2*r+1) (ro : Odd r) (ord : orderOf (q:ZMod r)=r-1)
    (cls : (p:ZMod q)≠1) (odd : Odd q)
local notation "U" => (ZMod p)ˣ
local notation "F" => ZMod q

include safe ro ord cls odd in
theorem criterion (f : R p q) (plus : z p q*f = f)
    (diff : ∃ i j, f.coeff i^2 ≠ f.coeff j^2) : f ∣ P p q := by
  have sq : P p q * P p q = 2 * P p q := by
    unfold P
    linear_combination z_sq p q - 4*z_T (p:=p) (q:=q) + 4*T_sq cls
  apply VariableOrbitSafeField.test sq
  intro K _ φ zero two
  have nz := ((two_unit p odd).map φ).ne_zero
  rw [map_ofNat] at nz
  have pos : χ φ (-1)= 1 := by
    have a : z p q*P p q=P p q := by
      unfold P
      linear_combination z_sq p q - 2*z_T (p:=p) (q:=q)
    have b := congrArg φ a
    rw [map_mul,two] at b
    rw [at_sign]
    exact mul_right_cancel₀ nz (b.trans (one_mul _).symm)
  have symm : ∀ i : U, π φ (f.coeff (-i))=χ φ (-1)*π φ (f.coeff i) := by
    intro i
    have a := congrArg (fun g : R p q => g.coeff i) plus
    rw [z,coeff_single_mul_apply,inv_neg,inv_one,neg_one_mul,one_mul] at a
    rw [a,pos,one_mul]
  have h := small safe ro ord odd φ f zero symm diff
  have trivial (i : U) : χ φ i=1 := by rw [parity safe ro φ h i,pos,ite_self]
  have ht : φ (T p q)=1 := by
    rw [expansion]
    simp only [T,coeff_pack,trivial,mul_one,←map_sum]
    rw [sum_const,card_univ,nsmul_eq_mul,ZMod.card_units,Nat.cast_sub hp.out.one_le,
      Nat.cast_one,mul_inv_cancel₀ (sub_ne_zero.mpr cls),map_one]
  rw [P,map_sub,map_add,map_one,map_mul,map_ofNat,←at_sign,pos,ht] at two
  exact nz (by linear_combination -two)

#print axioms criterion

end
end Proofs.Beal.VariableOrbitGeneralEven
