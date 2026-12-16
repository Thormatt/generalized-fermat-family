module

public import Proofs.Beal.VariableOrbitRoomInverse
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

/-! # Recover a cyclic integer vector from its evaluations at roots of unity -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomRecover
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitJacobi (J)
open Finset
variable {N : ℕ} [NeZero N] (large : 1<N) {z : ℂ} (hz : IsPrimitiveRoot z N)
include large hz

theorem kernel (a i : ZMod N) :
    (∑ j : ZMod N, ((z^i.val)/(z^a.val))^j.val) = if i=a then (N:ℂ) else 0 := by
  have nz := hz.ne_zero (NeZero.ne N)
  split_ifs with e
  · subst i
    simp [div_self (pow_ne_zero _ nz),ZMod.card]
  apply VariableOrbitRoomInverse.zero large
  · rw [div_pow,pow_right_comm _ i.val,pow_right_comm _ a.val,hz.pow_eq_one,one_pow,one_pow,
      div_one]
  rw [isUnit_iff_ne_zero,sub_ne_zero]
  intro eq
  have v := (div_eq_one_iff_eq (pow_ne_zero _ nz)).mp eq
  exact e (ZMod.val_injective _ (hz.pow_inj (ZMod.val_lt i) (ZMod.val_lt a) v))

theorem recover (c : ZMod N → ℕ) (a : ZMod N) :
    (∑ j : ZMod N, J c (z^j.val) / (z^a.val)^j.val) = (c a:ℂ) * N := by
  simp only [J,Finset.sum_div]
  rw [sum_comm]
  calc
    _ = ∑ i : ZMod N, (c i:ℂ) * ∑ j : ZMod N, ((z^i.val)/(z^a.val))^j.val := by
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [pow_right_comm z j.val,div_pow,mul_div_assoc]
    _ = _ := by simp [kernel large hz]

omit hz in
theorem equal {c d : ZMod N → ℕ} (h : ∀ z : ℂ, z^N=1 → J c z = J d z) : c = d := by
  have pr := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  funext i
  have eq := (recover large pr c i).symm.trans
    ((sum_congr rfl (fun j _ => congrArg (fun x : ℂ => x / _)
      (h _ (by rw [pow_right_comm,pr.pow_eq_one,one_pow])))).trans (recover large pr d i))
  exact_mod_cast mul_right_cancel₀ (show (N:ℂ) ≠ 0 by exact_mod_cast NeZero.ne N) eq

#print axioms kernel
#print axioms equal

end
end Proofs.Beal.VariableOrbitRoomRecover
