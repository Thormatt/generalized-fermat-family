module

public import Proofs.Beal.VariableOrbitSlopeCommon
public import Proofs.Beal.VariableOrbitSlopeBound
import Mathlib.Tactic

/-! # Slope trichotomy from the common trace polynomial

No order or size test between p and q is used. Subsets of the active
columns are allowed, as long as they already exclude every trace.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSlopeCriterion
open Polynomial VariableSlope VariableCrossBuckets VariableAwaySlope
open VariableOrbitSlopeQuotient (π)
open VariableOrbitSlopeChebyshev (U trace)
open VariableOrbitSlopeTrace (column active root)
open VariableOrbitSlopeCommon (common Test)
open VariableOrbitSlopeBound (unique)
noncomputable section
set_option maxHeartbeats 1100000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "R" => ZMod (q^2)

theorem forced (ne : q≠p) (po : Odd p) (odd : Odd q) (ok : Test p q) {t : R}
    (hd : cyclotomic p R ∣ crossDifference q 1 t) : t=0 ∨ t=1 ∨ 1+t=0 := by
  by_cases zero : π q t=0
  · left
    refine unique ne po hd (zero.trans (map_zero _).symm) ?_
    simp [crossDifference]
  right
  by_cases one : π q t=1
  · left
    exact unique ne po hd (one.trans (map_one _).symm) (by simp [crossDifference])
  right
  by_cases neg : π q t= -1
  · rw [add_eq_zero_iff_eq_neg']
    refine unique ne po hd (by rw [map_neg,map_one,neg]) ?_
    rw [crossDifference,map_neg,map_one,one_mul,one_mul,
      show (-1:R[X])+X = -(1 + -1 * X) by ring,
      show (-1:R[X])+X^q = -(1 + -1 * X^q) by ring,odd.neg_pow]
    ring
  obtain ⟨i,hi,bad⟩ := ok (trace (π q t)) (VariableOrbitSlopePeriod.root odd zero one neg)
  exact (bad (root odd t zero one neg hi (bucket_zero ne hd i))).elim

theorem normalized (ne : q≠p) (po : Odd p) (odd : Odd q) (ok : Test p q) :
    Normalized p q := fun _ hd _ => forced ne po odd ok hd

theorem checked (ne : q≠p) (po : Odd p) (odd : Odd q) (ok : Test p q) :
    Sound p q := VariableAwaySlope.sound (normalized ne po odd ok) odd

theorem sound (ne : q≠p) (po : Odd p) (odd : Odd q)
    (ok : IsCoprime (U ((q-1)/2)) (common p q)) : Sound p q :=
  checked ne po odd (VariableOrbitSlopeCommon.coprime ok)

theorem partial_test (ne : q≠p) (po : Odd p) (odd : Odd q)
    {s : Finset ℕ} (hs : s ⊆ active p q)
    (ok : IsCoprime (U ((q-1)/2)) (s.gcd (fun i => column p q i))) : Sound p q :=
  checked ne po odd (VariableOrbitSlopeCommon.subset hs ok)

#print axioms forced
#print axioms normalized
#print axioms checked
#print axioms sound
#print axioms partial_test

end
end Proofs.Beal.VariableOrbitSlopeCriterion
