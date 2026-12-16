module

public import Proofs.Beal.VariableOrbitRoomSplitField
import Mathlib.Tactic

/-! # Passing an integral congruence to the unramified splitting ring -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomScoreWitt
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableWitt
variable {q : ℕ} [hq : Fact q.Prime] (K : Type*) [Field K] [Finite K] [CharP K q]

theorem prime : Prime (q:W q K) := (WittVector.irreducible q).prime

theorem base (a : ℤ) : (q:W q K) ∣ (a:W q K) ↔ (q:ℤ) ∣ a := by
  rw [← kernel q K,map_intCast,CharP.intCast_eq_zero_iff K q]

theorem congruence (r : ℕ) (a : ℤ) : (q:W q K)^r ∣ (a:W q K) ↔ (q:ℤ)^r ∣ a := by
  induction r generalizing a with
  | zero => simp
  | succ r ih =>
    rw [pow_succ',pow_succ']
    by_cases dv : (q:ℤ) ∣ a
    · obtain ⟨b,rfl⟩ := dv
      rw [Int.cast_mul,Int.cast_natCast,
        mul_dvd_mul_iff_left (prime K).ne_zero,
        mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hq.out.ne_zero),ih b]
    exact iff_of_false (fun h => dv ((base K a).mp (dvd_of_mul_right_dvd h)))
      (fun h => dv (dvd_of_mul_right_dvd h))

#print axioms prime
#print axioms congruence

end
end Proofs.Beal.VariableOrbitRoomScoreWitt
