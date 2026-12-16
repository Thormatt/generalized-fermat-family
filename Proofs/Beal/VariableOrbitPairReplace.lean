module

public import Proofs.Beal.VariableOrbitPairExact
import Mathlib.Tactic

/-! # The cost of restoring the diagonal to the sample size -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairReplace
noncomputable section

open Finset
set_option maxHeartbeats 1000000

theorem restore (Q : Finset ℕ) {p c : ℕ} (pos : 0<p-1) (le : c≤p-1) {x B : ℝ}
    (one : 1≤B)
    (err : |x - (c:ℝ)*(((Q.erase p).card:ℝ)/((p-1:ℕ):ℝ))| ≤ B) :
    |x - (c:ℝ)*((Q.card:ℝ)/((p-1:ℕ):ℝ))| ≤ 2*B := by
  have diff : (Q.card:ℝ) - (Q.erase p).card ≤ 1 := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show Q.card ≤ 1+(Q.erase p).card by rw [card_erase_eq_ite];split <;> omega)
  have nn : 0 ≤ (Q.card:ℝ) - (Q.erase p).card :=
    sub_nonneg.mpr (Nat.cast_le.mpr card_erase_le)
  have pp : (0:ℝ)<((p-1:ℕ):ℝ) := by exact_mod_cast pos
  refine (abs_sub_le x ((c:ℝ)*(((Q.erase p).card:ℝ)/((p-1:ℕ):ℝ))) _).trans ?_
  rw [two_mul B]
  refine add_le_add err (le_trans ?_ one)
  rw [abs_sub_comm,←mul_sub,←sub_div,abs_of_nonneg (by positivity),←mul_div_assoc]
  rw [div_le_iff₀ pp,one_mul]
  exact (mul_le_mul_of_nonneg_left diff (Nat.cast_nonneg c)).trans
    ((mul_one _).le.trans (Nat.cast_le.mpr le))

variable {X v : ℕ} (Q : Finset ℕ) (big : 2≤v) (size : v^32≤X) (many : X ≤ v*Q.card)
include big many

theorem base : (X:ℝ)/(v:ℝ)^5 ≤ (Q.card:ℝ)/v^4 := by
  have vp : 0<v := by omega
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr many) (by positivity : 0≤(v:ℝ)^5)).trans ?_
  rw [Nat.cast_mul]
  exact le_of_eq (by field_simp)

theorem scale : (v:ℝ)*((X:ℝ)/(v:ℝ)^5) ≤ (Q.card:ℝ)/v^3 := by
  have vp : 0<v := by omega
  exact (mul_le_mul_of_nonneg_left (base Q big many) (Nat.cast_nonneg v)).trans_eq
    (by field_simp)

include size in
theorem one {e : ℕ} (low : e<32) : 1≤(Q.card:ℝ)/v^e := by
  have vp : 0<v := by omega
  rw [le_div_iff₀ (by positivity),one_mul]
  have n : v^e ≤ Q.card := by
    apply Nat.le_of_mul_le_mul_left _ vp
    rw [←pow_succ']
    exact (Nat.pow_le_pow_right vp low).trans (size.trans many)
  exact_mod_cast n

#print axioms restore
#print axioms one

end
end Proofs.Beal.VariableOrbitPairReplace
