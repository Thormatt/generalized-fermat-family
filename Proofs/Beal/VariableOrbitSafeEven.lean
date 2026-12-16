module

public import Proofs.Beal.VariableOrbitSafeOdd
import Mathlib.Tactic

/-! # The folded real condition is automatic at these safe primes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSafeEven
open Finset MonoidAlgebra VariableOrbitProgressionConvolution
open VariableOrbitSafeField VariableOrbitSafeParity
noncomputable section
set_option maxHeartbeats 1500000

variable {p q r : ℕ} [hp : Fact p.Prime] [hr : Fact r.Prime] [hq : Fact q.Prime]
    (safe : p=2*r+1) (ro : Odd r) (ord : orderOf (q:ZMod r)=r-1)
    (cls : (p:ZMod q)= -1) (odd : Odd q)
local notation "U" => (ZMod p)ˣ
local notation "F" => ZMod q

include safe ro ord cls odd in
theorem criterion (f : R p q) (plus : z p q*f = f)
    (diff : ∃ i j, f.coeff i^2 ≠ f.coeff j^2) : f ∣ P p q := by
  have sq : P p q * P p q = 2 * P p q := by
    unfold P
    linear_combination z_sq p q - 4*z_T (p:=p) (q:=q) + 4*T_sq cls odd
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
      Nat.cast_one,cls,show (-1:F)-1= -2 by ring,
      mul_inv_cancel₀ (neg_ne_zero.mpr (two_ne odd)),map_one]
  rw [P,map_sub,map_add,map_one,map_mul,map_ofNat,←at_sign,pos,ht] at two
  exact nz (by linear_combination -two)

theorem different_C (large : q<p) : ∃ i j, (C p q).coeff i^2 ≠ (C p q).coeff j^2 := by
  refine ⟨1,VariableOrbitSafeOdd.atQ large,?_⟩
  simp only [C,coeff_pack,VariableOrbitProgressionDigits.C,VariableOrbitProgressionHarmonic.harmonic,
    VariableOrbitSafeOdd.atQ_val,Units.val_one,ZMod.val_one,
    Nat.mod_eq_of_lt hq.out.one_lt,Nat.mod_self,
    show Ico 1 (1+1)={(1:ℕ)} by decide,sum_singleton,Nat.cast_one,inv_one,
    Nat.zero_add,Ico_self,sum_empty,neg_zero,zero_pow (by decide : 2≠0)]
  exact pow_ne_zero 2 (neg_ne_zero.mpr one_ne_zero)

#print axioms criterion
#print axioms different_C

end
end Proofs.Beal.VariableOrbitSafeEven
