module

public import Proofs.Beal.VariableOrbitShiftLaurent
import Mathlib.Tactic

/-! # The constant coefficients cannot agree

At primes p greater than seven the eighth power has constant
coefficient one. For p equal to seven this coefficient is −7.
Both remain nonzero in the presence of a primitive p-th root.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftCompare
open Finset
open VariableOrbitRayOrbitSum (phase)
open VariableOrbitRayWildAxis (delta)
open VariableOrbitShiftLaurent (clear eighth sixth coeff)
noncomputable section
set_option maxHeartbeats 850000

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] {w : K}
local notation "P" => ZMod p

private theorem small (large : 7≤p) {j : ℕ} (lo : 0<j) (hi : j<7) : coeff p K j = 0 :=
  ite_eq_right (Nat.not_dvd_of_pos_of_lt lo (hi.trans_le large))

theorem sum_ne (hw : IsPrimitiveRoot w p) (large : 7≤p) :
    ∑ u : P, (1-phase w u)^8 ≠ 0 := by
  have off : coeff p K 8 = 0 := by
    apply ite_eq_right
    intro h
    have d : p ∣ 2 := hp.out.dvd_of_dvd_pow (show p ∣ 2^3 from h)
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) d
  rw [eighth hw,small large (by decide : 0<1) (by decide),
    small large (by decide : 0<2) (by decide),small large (by decide : 0<3) (by decide),
    small large (by decide : 0<4) (by decide),small large (by decide : 0<5) (by decide),
    small large (by decide : 0<6) (by decide),off]
  simp only [mul_zero,sub_zero,add_zero]
  by_cases pe : p = 7
  · have n : (7:K) ≠ 0 := by simpa only [pe,Nat.cast_ofNat] using hw.neZero'.out
    rw [coeff,ite_eq_left (by rw [pe]),pe]
    push_cast
    convert neg_ne_zero.mpr (pow_ne_zero 2 n) using 1
    ring
  rw [coeff,ite_eq_right (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)),mul_zero,sub_zero]
  exact hw.neZero'.out

theorem impossible (hw : IsPrimitiveRoot w p) (large : 7≤p) {C : K} (ne : C≠0)
    (identity : ∀ u : P, C^2 * delta (phase w u)^4 =
      (p:K)^2 * (delta (phase w u)^2 - 4*delta (phase w u))) : False := by
  have eq := sum_congr (show (univ : Finset P) = univ from rfl)
    (fun u (_ : u ∈ (univ : Finset P)) =>
      clear (x:=phase w u) (pow_ne_zero u.val (hw.ne_zero hp.out.ne_zero)) (identity u))
  rw [← mul_sum,← mul_sum,sixth hw,small large (by decide : 0<2) (by decide),
    small large (by decide : 0<4) (by decide),small large (by decide : 0<6) (by decide),
    mul_zero,sub_zero,add_zero,mul_zero] at eq
  exact mul_ne_zero (pow_ne_zero 2 ne) (sum_ne hw large) eq

#print axioms sum_ne
#print axioms impossible

end
end Proofs.Beal.VariableOrbitShiftCompare
