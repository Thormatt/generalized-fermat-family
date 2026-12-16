module

public import Proofs.Beal.VariableOrbitOddMomentPeriod
import Mathlib.Tactic

/-! # A difference formula for the row at the negative boundary -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepRow
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset VariableOrbitOddMomentCarry
open VariableOrbitOddMomentFold (averaged)
variable {q a : ℕ} [hq : Fact q.Prime] {l d : ZMod q}

theorem step (na : l^a≠1) (d : ZMod q) (n : ℕ) :
    series a l d n - series a l d (n+a) = atom l d n := by
  let f (j : ℕ) := atom l d (n+j*a)
  have shift := sum_range_succ f q
  rw [sum_range_succ'] at shift
  have e : (∑ j ∈ range q, f j) - (∑ j ∈ range q, f (j+1)) = f 0 - f q := by
    linear_combination -shift
  have w : ∀ j, atom l d (n+a+j*a)=f (j+1) := by
    intro j
    rw [show n+a+j*a=n+(j+1)*a by ring]
  unfold series averaged
  simp_rw [w]
  rw [←sub_div,div_eq_iff (sub_ne_zero.mpr (Ne.symm na))]
  change (∑ j ∈ range q, f j) - (∑ j ∈ range q, f (j+1)) = _
  rw [e]
  simp only [f,zero_mul,add_zero,Nat.mul_comm q a,atom_step]
  ring

theorem difference (nl : l≠0) (na : l^a≠1) (d : ZMod q) (e : span q∣a+1) (n : ℕ) :
    series a l d (n+1) - series a l d n = atom l d (n+1) := by
  have eq : n+1+a ≡ n [MOD span q] := by
    rw [show n+1+a=n+(a+1) by omega]
    exact (Nat.modEq_zero_iff_dvd.mpr e).add_left n |>.trans (by simp [Nat.ModEq])
  rw [←step na d (n+1),series_mod nl (Nat.ModEq.refl a) eq]

theorem opposite (nl : l≠0) (d : ZMod q) (e : span q∣a+1) {u : ℕ} (hu : u<q) :
    series a l d (q-1-u) = series a l d (label q a u)*l := by
  have eq : label q a u+1*q ≡ q-1-u [MOD span q] := by
    apply Nat.ModEq.add_right_cancel' (u+1)
    rw [show label q a u+1*q+(u+1)=label q a u+u+1+q by ring,
      show q-1-u+(u+1)=q by omega]
    exact (((label_eq q a u).add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr e)).add_right q
      |>.trans (by simp [Nat.ModEq])
  rw [←series_mod nl (Nat.ModEq.refl a) eq,series_step,pow_one]

#print axioms difference
#print axioms opposite

end
end Proofs.Beal.VariableOrbitOddDeepRow
