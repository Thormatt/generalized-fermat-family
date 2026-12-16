module

public import Proofs.Beal.VariableOrbitOddDeepSwap
public import Proofs.Beal.VariableOrbitOddDeepHarmonic
import Mathlib.Tactic

/-! # Read the half-harmonic sum at the extra cut -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepHalf
open Finset
noncomputable section
set_option maxHeartbeats 1000000

variable {q : ℕ} [hq : Fact q.Prime]
local notation "F" => ZMod q
open VariableOrbitOddDeepSwap VariableOrbitOddDeepTransform VariableOrbitOddDeepParity
private theorem val (hl : 3<q) (l : F) {y : F} (ny : y≠0) :
    l^(2*y).val * (l^2)^(-y).val = if y.val < q/2+1 then l^2 else l := by
  let _ : NeZero y := ⟨ny⟩
  obtain ⟨n,r⟩ := hq.out.odd_of_ne_two (by omega)
  have ly := y.val_lt
  rw [two_mul,ZMod.val_add,ZMod.val_neg_of_ne_zero y,←pow_mul,←pow_add]
  split
  · rw [Nat.mod_eq_of_lt (by omega : y.val+y.val<q),
      show y.val+y.val+2*(q-y.val)=q*2 by omega,pow_mul,ZMod.pow_card]
  · rw [Nat.mod_eq_sub_mod (by omega : q≤y.val+y.val),
      Nat.mod_eq_of_lt (by omega : y.val+y.val-q<q),
      show y.val+y.val-q+2*(q-y.val)=q by omega,ZMod.pow_card]

private theorem index (hl : 3<q) :
    (∑ y : F, if y.val < q/2+1 then y⁻¹ else 0) =
      ∑ i ∈ Ico 1 (q/2+1), (i:F)⁻¹ := by
  have e := VariableOrbitRayFourier.to_range (p:=q)
    (fun n => if n<q/2+1 then (n:F)⁻¹ else 0)
  rw [←sum_range_add_sum_Ico _ (by omega : q/2+1≤q)] at e
  have z : ∑ i ∈ Ico (q/2+1) q, (if i<q/2+1 then (i:F)⁻¹ else 0) = 0 := by
    apply sum_eq_zero
    intro i hi
    exact ite_eq_right (not_lt.mpr (mem_Ico.mp hi).1)
  rw [z,add_zero] at e
  rw [sum_congr (s₂:=range (q/2+1)) (f:=fun n => if n<q/2+1 then (n:F)⁻¹ else 0)
      (g:=fun n => (n:F)⁻¹) rfl (fun _ hn => ite_eq_left (mem_range.mp hn)),
    ←sum_range_add_sum_Ico _ (show 1≤q/2+1 by omega),sum_range_one] at e
  simpa only [ZMod.natCast_zmod_val,Nat.cast_zero,inv_zero,zero_add] using e

theorem evaluate (hl : 3<q) (l : F) {t : F} (ht : t*2=1) :
    psi l (l^2) (-t) =
      ((l^2-l)*2⁻¹) * ∑ i ∈ Ico 1 (q/2+1), (i:F)⁻¹ := by
  have each (y : F) : W l (2*y) * (l^2)^((2*y)*(-t)).val =
      (l * 2⁻¹) * y⁻¹ + ((l^2-l)*2⁻¹) * (if y.val<q/2+1 then y⁻¹ else 0) := by
    by_cases hy : y=0
    · simp [hy,W]
    have s : 2*y*(-t)= -y := by rw [mul_neg,mul_comm _ t,←mul_assoc,ht,one_mul]
    rw [s,W,mul_inv,mul_right_comm, val hl l hy]
    split <;> ring
  unfold psi
  rw [←Equiv.sum_comp (Equiv.mulLeft₀ (2:F) (two hl))
    (fun x : F => W l x * (l^2)^(x*(-t)).val)]
  simp only [Equiv.mulLeft₀_apply,each,sum_add_distrib,←mul_sum,index hl]
  have hi : (∑ y : F, y⁻¹) = 0 := by
    simpa using VariableOrbitOddDeepHarmonic.inverse hl 1 (by decide)
  rw [hi,mul_zero,zero_add]

#print axioms evaluate

end
end Proofs.Beal.VariableOrbitOddDeepHalf
