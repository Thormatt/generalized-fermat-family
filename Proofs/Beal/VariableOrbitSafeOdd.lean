module

public import Proofs.Beal.VariableOrbitSafeParity
import Mathlib.Tactic

/-! # Odd rows of a safe prime reduce to a single signed sum -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSafeOdd
open Finset MonoidAlgebra VariableOrbitProgressionConvolution
open VariableOrbitSafeField VariableOrbitSafeParity
noncomputable section
set_option maxHeartbeats 1500000

variable {p q r : ℕ} [hp : Fact p.Prime] [hr : Fact r.Prime] [hq : Fact q.Prime]
    (safe : p=2*r+1) (ro : Odd r) (ord : orderOf (q:ZMod r)=r-1) (odd : Odd q)
local notation "U" => (ZMod p)ˣ
local notation "F" => ZMod q

include safe ro ord odd in
theorem criterion (f : R p q) (anti : z p q*f = -f)
    (diff : ∃ i j, f.coeff i^2 ≠ f.coeff j^2) :
    f ∣ M p q ↔ signed r f ≠ 0 := by
  constructor
  · rintro ⟨g,e⟩ zero
    have a := target (q:=q) safe ro
    rw [e,product safe,zero,zero_mul] at a
    exact two_ne odd a.symm
  · intro nz
    have sq : M p q * M p q = 2 * M p q := by unfold M; linear_combination z_sq p q
    apply VariableOrbitSafeField.test sq
    intro K _ φ zero two
    have neg : χ φ (-1)= -1 := by
      rw [at_sign]
      rw [M,map_sub,map_one] at two
      linear_combination -two
    have symm : ∀ i : U, π φ (f.coeff (-i))=χ φ (-1)*π φ (f.coeff i) := by
      intro i
      have a := congrArg (fun g : R p q => g.coeff i) anti
      rw [z,coeff_single_mul_apply,inv_neg,inv_one,neg_one_mul,one_mul,
        coeff_neg,Finsupp.neg_apply] at a
      rw [a,map_neg,neg,neg_one_mul]
    have h := small safe ro ord odd φ f zero symm diff
    apply nz
    apply (π φ).injective
    rw [map_zero,←zero,expansion,signed,map_sum]
    apply sum_congr rfl
    intro i _
    rw [parity safe ro φ h i,neg]
    split <;> simp

def atQ (large : q<p) : U := Units.mk0 (q:ZMod p) (by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hq.out.pos large)

theorem atQ_val (large : q<p) : (atQ large:ZMod p).val=q := ZMod.val_natCast_of_lt large

include odd in
theorem different_A (large : q<p) : ∃ i j, (A p q).coeff i^2 ≠ (A p q).coeff j^2 := by
  refine ⟨1,atQ large,?_⟩
  rw [A,coeff_pack,coeff_pack,atQ_val,Units.val_one,ZMod.val_one,
    Nat.cast_one,ZMod.natCast_self]
  intro e
  exact pow_ne_zero 3 (two_ne odd) (by linear_combination e)

include odd in
theorem different_B (large : q<p) (t : ℕ) :
    ∃ i j, (B p q t).coeff i^2 ≠ (B p q t).coeff j^2 := by
  refine ⟨1,atQ large,?_⟩
  simp only [B,coeff_pack,atQ_val,Units.val_one,ZMod.val_one,
    Nat.mod_eq_of_lt hq.out.one_lt,Nat.mod_self,
    show Ico 1 (1+1)={(1:ℕ)} by decide,sum_singleton,Nat.cast_one,one_pow,mul_one,
    Nat.zero_add,Ico_self,sum_empty,mul_zero,zero_pow (by decide : 2≠0)]
  exact pow_ne_zero 2 (two_ne odd)

#print axioms criterion
#print axioms different_A
#print axioms different_B

end
end Proofs.Beal.VariableOrbitSafeOdd
