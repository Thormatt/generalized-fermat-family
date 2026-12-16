module

public import Proofs.Beal.VariableOrbitShiftRealAction
import Mathlib.Tactic

/-! # Annihilation by the real row in all conductor orders -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftRealAnnihilate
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

open VariableOrbitBernoulliFinite (row)
open VariableOrbitProgressionConvolution (pack coeff_pack two_ne z convolution)
open VariableOrbitShiftRealCoefficient (C)
open VariableOrbitShiftRealAction (D recurrence)

omit hq in
private theorem climb (x : U → Q) (step : ∀ k l : U, (l:P)=1+k → x k=x 1 → x l=x 1)
    (i : U) : x i=x 1 := by
  suffices ∀ n : ℕ, ∀ l : U, (l:P).val=n → x l=x 1 from this _ i rfl
  intro n
  induction n with
  | zero =>
    intro l e
    exact (Nat.ne_of_gt (ZMod.val_pos.mpr l.ne_zero) e).elim
  | succ n ih =>
    intro l e
    have eq : (l:P)=(n:P)+1 := by rw [←Nat.cast_succ,Nat.succ_eq_add_one,←e,ZMod.natCast_zmod_val]
    by_cases b : n=0
    · have : l=1 := Units.ext (by rw [eq,b,Nat.cast_zero,zero_add,Units.val_one])
      rw [this]
    have small : n<p := by have := (l:P).val_lt;omega
    have nz : (n:P)≠0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero b) small
    let k : U := Units.mk0 (n:P) nz
    have krep : (k:P)=(n:P) := rfl
    exact step k l (by rw [eq,krep,add_comm]) (ih k (by rw [krep,ZMod.val_natCast_of_lt small]))

theorem total (f : U → Q) (norm : ∑ i, f i=0) :
    ∑ i, D f i=0 := by
  simp only [D,convolution,coeff_pack]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  rw [←mul_sum,show (∑ b : U, f (i⁻¹*b))=∑ b : U, f b from
    Equiv.sum_comp (Equiv.mulLeft i⁻¹) f,norm,mul_zero]

variable (h : p≠q) (odd : Odd q) (cop : (p:ZMod q)≠1)
    (f : (ZMod p)ˣ → ZMod q) (norm : ∑ i, f i=0)
    (kill : ∀ k : (ZMod p)ˣ, k≠ -1 → ∀ b : (ZMod p)ˣ,
      ∑ i : (ZMod p)ˣ, C h k i * f (i⁻¹*b)=0)

include odd norm kill in
theorem fixed (i : U) : D f i=D f 1 := by
  apply climb (D f) _ i
  intro k l adj ih
  have nk : k ≠ -1 := by
    intro e
    apply l.ne_zero
    rw [adj,e,Units.val_neg,Units.val_one,add_neg_cancel]
  have r := recurrence h odd f norm adj 1 (kill k nk 1)
  rw [mul_one,mul_one,ih,←two_mul] at r
  exact mul_left_cancel₀ (two_ne odd) r

include odd cop norm kill

theorem annihilate : row p q (q-1) * pack f = 0 := by
  have van : D f 1=0 := by
    have sum := total f norm
    simp only [fixed h odd f norm kill,sum_const,card_univ,ZMod.card_units,nsmul_eq_mul,
      Nat.cast_sub hp.out.one_le,Nat.cast_one] at sum
    exact (mul_eq_zero.mp sum).resolve_left (sub_ne_zero.mpr cop)
  apply MonoidAlgebra.ext
  ext i
  exact (fixed h odd f norm kill i).trans van

theorem trivial (even : ∀ i, f (-i)=f i)
    (dvd : row p q (q-1) ∣ VariableOrbitUniversalAlgebra.P p q) : ∀ i, f i=0 := by
  intro i
  have zero : VariableOrbitUniversalAlgebra.P p q * pack f=0 := by
    obtain ⟨x,eq⟩ := dvd
    rw [eq,mul_right_comm,annihilate h odd cop f norm kill,zero_mul]
  have t := VariableOrbitUniversalAlgebra.sum_T (pack f) i
  simp only [coeff_pack,norm,zero_mul] at t
  have e := congrArg (fun r : VariableOrbitProgressionConvolution.R p q => r.coeff i) zero
  rw [VariableOrbitUniversalAlgebra.P,sub_mul,add_mul,one_mul,mul_assoc,
    mul_comm (VariableOrbitUniversalAlgebra.T p q),two_mul,z] at e
  simp only [MonoidAlgebra.coeff_sub,MonoidAlgebra.coeff_add,Finsupp.sub_apply,Finsupp.add_apply,
    MonoidAlgebra.coeff_single_mul_apply,coeff_pack,inv_neg,inv_one,neg_one_mul,one_mul,even,
    t,add_zero,sub_zero,MonoidAlgebra.coeff_zero,Finsupp.zero_apply] at e
  rw [←two_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (two_ne odd)

#print axioms total
#print axioms fixed
#print axioms annihilate
#print axioms trivial

end
end Proofs.Beal.VariableOrbitShiftRealAnnihilate
