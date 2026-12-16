module

public import Proofs.Beal.VariableOrbitRayFourier
import Mathlib.Tactic

/-! # Geometric moments in the prime field -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepEuler
open Finset
noncomputable section
set_option maxHeartbeats 1000000

variable {q : ℕ} [hq : Fact q.Prime]
local notation "F" => ZMod q

theorem geom {l : F} (ne : l≠1) :
    ∑ i ∈ range q, l^i = 1 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  rw [mul_geom_sum,ZMod.pow_card,mul_one]

theorem proper {l : F} (ne : l≠1) :
    ∑ i ∈ Ico 1 q, l^i = 0 := by
  rw [sum_Ico_eq_sub _ hq.out.one_le,geom ne,sum_range_one,pow_zero,sub_self]

theorem first {l : F} (ne : l≠1) :
    (1-l) * (∑ i ∈ range q, (i:F)*l^i) = l := by
  have a := VariableOrbitRayFourier.weighted l q
  rw [geom ne, ZMod.natCast_self, zero_mul, mul_one] at a
  linear_combination -a

theorem second (l : F) (n : ℕ) :
    (1-l) * (∑ i ∈ range n, (i:F)^2*l^i) =
      l * (2 * (∑ i ∈ range n, (i:F)*l^i) + ∑ i ∈ range n, l^i) - (n:F)^2*l^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ, Nat.cast_succ,pow_succ l n]
    linear_combination ih

theorem square {l : F} (ne : l≠1) :
    (1-l)^2 * (∑ x : F, x^2*l^x.val) = l*(1+l) := by
  have f : (∑ x : F, x^2*l^x.val) = ∑ i ∈ range q, (i:F)^2*l^i := by
    simpa only [ZMod.natCast_zmod_val] using
      VariableOrbitRayFourier.to_range (p:=q) (fun i => (i:F)^2*l^i)
  rw [f,sq,mul_assoc,second,geom ne,ZMod.natCast_self,zero_pow (by decide : 2≠0),
    zero_mul,sub_zero]
  linear_combination 2*l*first ne

#print axioms proper
#print axioms square

end
end Proofs.Beal.VariableOrbitOddDeepEuler
