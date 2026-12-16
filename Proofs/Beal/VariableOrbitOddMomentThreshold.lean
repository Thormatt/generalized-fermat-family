module

public import Proofs.Beal.VariableOrbitOddMomentSplit
public import Proofs.Beal.VariableOrbitOddMomentCycle
import Mathlib.Tactic

/-! # The two periodic sums at a column threshold -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentThreshold
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset VariableOrbitOddMomentGrid VariableOrbitOddMomentCycle
variable {q : ℕ} {A u x r : ℕ}
local notation "Q" => (q-1)

theorem shift {n b M : ℕ} (pos : 0<M) (le : b ≤ n) :
    (n+M-b%M)%M = (n-b)%M := by
  have h : n+M-b%M+b%M ≡ n-b+b [MOD M] := by
    rw [Nat.sub_add_cancel (by have := Nat.mod_lt b pos; omega),Nat.sub_add_cancel le]
    exact (Nat.add_modulus_modEq_iff).mpr (Nat.ModEq.refl _)
  exact (Nat.mod_modEq b M).add_right_cancel h

theorem up (pos : 1<q) (le : x≤(u+1)*A) :
    v q true A u x = ((u+1)*A-x)%Q := by
  exact shift (by omega) le

theorem down (pos : 1<q) (le : u*A ≤ x+1) :
    v q false A u x = (x+1-u*A)%Q := by
  exact shift (by omega) le

theorem parts {R : Type*} [AddCommGroup R] (f g : ℕ → R) (le : r≤A) :
    ∑ t ∈ range A, (if t<r then f t else g t) =
      ∑ t ∈ range A, g t + ∑ t ∈ range r, f t - ∑ t ∈ range r, g t := by
  rw [←sum_range_add_sum_Ico _ le]
  have e : (∑ i ∈ range r, if i<r then f i else g i) = ∑ i ∈ range r, f i :=
    sum_congr rfl fun i hi => ite_eq_left (mem_range.mp hi)
  have h : (∑ i ∈ Ico r A, if i<r then f i else g i) = ∑ i ∈ Ico r A, g i :=
    sum_congr rfl fun i hi => ite_eq_right (not_lt.mpr (mem_Ico.mp hi).1)
  rw [e,h,sum_Ico_eq_sub _ le]
  abel

variable (P : ℕ → ZMod q)

theorem combine (pos : 1<q) (bal : Balanced P) (le : r≤A)
    (s : Bool) (same : v q s A u x = r%Q) :
    ∑ t ∈ range A, (if t<r then seq P u t
      else seq P (if s then u+1 else u+q*Q-1) t) = term q P s A u x := by
  rw [parts _ _ le,term]
  rw [same,←V_eq P pos bal,←V_eq P pos bal,←V_eq P pos bal]
  simp only [V,Nat.mod_mod]

#print axioms combine

end
end Proofs.Beal.VariableOrbitOddMomentThreshold
