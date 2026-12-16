module

public import Proofs.Beal.VariableOrbitGaussFractions
import Mathlib.Tactic

/-! # The digit sum and the Frobenius orbit sum -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitGaussDigits
open Finset VariableOrbitGaussFractions
noncomputable section
set_option maxHeartbeats 700000

variable {p q d : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

theorem partial_sum (i : ZMod p) (d : ℕ) :
    p*(Nat.digits q (initial i q d)).sum + remainder i q d =
      i.val + (q-1)*∑ j ∈ range d, (i*(q:ZMod p)^j).val := by
  induction d with
  | zero => simp [initial,remainder,Nat.div_eq_of_lt i.val_lt]
  | succ d ih =>
    rw [next,mul_add,sum_range_succ,mul_add (q-1)]
    have e := (step i q d).2
    have h : q*remainder i q d = (q-1)*(i*(q:ZMod p)^d).val + remainder i q d := by
      rw [Nat.sub_mul,one_mul,remainder]
      exact (Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hq.out.pos)).symm
    omega

theorem formula (i : ZMod p) (dv : p ∣ q^d-1) :
    p*(Nat.digits q (i.val*((q^d-1)/p))).sum =
      (q-1)*∑ j ∈ range d, (i*(q:ZMod p)^j).val := by
  have e : i.val*q^d=i.val+p*(i.val*((q^d-1)/p)) := by
    rw [mul_left_comm p,Nat.mul_div_cancel' dv,←mul_one_add,add_comm 1,
      Nat.sub_add_cancel (show 1≤q^d from pow_pos hq.out.pos _)]
  have s : initial i q d=i.val*((q^d-1)/p) := by
    rw [initial,e,Nat.add_mul_div_left _ _ hp.out.pos,Nat.div_eq_of_lt i.val_lt,zero_add]
  have r : remainder i q d=i.val := by
    rw [remainder_eq,e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.val_lt]
  have h := partial_sum (q:=q) i d
  rw [s,r] at h
  omega

theorem complement {k : ℕ} (hk : k<q^d) :
    (Nat.digits q k).sum + (Nat.digits q (q^d-1-k)).sum=d*(q-1) := by
  induction d generalizing k with
  | zero =>
    rw [pow_zero] at hk
    simp [show k=0 by omega]
  | succ d ih =>
    have r : k%q < q := Nat.mod_lt k hq.out.pos
    have s : k/q < q^d := (Nat.div_lt_iff_lt_mul hq.out.pos).mpr (by rwa [←pow_succ])
    have e : q^(d+1)-1-k = q-1-k%q + q*(q^d-1-k/q) := by
      rw [pow_succ',Nat.mul_sub,Nat.mul_sub,mul_one]
      have u := Nat.mod_add_div k q
      have v := Nat.mul_le_mul_left q s
      rw [Nat.mul_succ] at v
      rw [pow_succ'] at hk
      omega
    rw [e,append _ (by omega : q-1-k%q < q)]
    have f : (Nat.digits q k).sum=k%q + (Nat.digits q (k/q)).sum := by
      simpa only [Nat.mod_add_div] using append (k/q) r
    rw [f,Nat.succ_mul]
    have := ih s
    omega

#print axioms formula
#print axioms complement
end
end Proofs.Beal.VariableOrbitGaussDigits
