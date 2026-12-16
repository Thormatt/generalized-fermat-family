module

public import Proofs.Beal.VariableOrbitSlopeNormalized
public import Proofs.Beal.VariableOrbitGeneralResultant
import Mathlib.Tactic

/-! # A slope resultant including the homogeneous alternatives -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitFilteredScalar
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial VariableAwaySlope
open VariableOrbitSlopeChebyshev (U polynomial)
open VariableOrbitSlopeFilter (combined)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

def scalar (p q : ℕ) [Fact q.Prime] : ZMod q :=
  if p<q then resultant (U ((q-1)/2)) (combined p q) else 1

omit hp in
theorem criterion (odd : Odd q) :
    scalar p q≠0 ↔ (p<q → IsCoprime (U ((q-1)/2)) (combined p q)) := by
  by_cases lt : p<q
  · have mon : (U ((q-1)/2) : (ZMod q)[X]).Monic := by
      have eq : (q-1)/2=(q-1)/2-1+1 := by
        obtain ⟨k,hk⟩ := odd
        have := hq.out.two_le
        omega
      rw [eq]
      exact (polynomial _).1
    rw [scalar,ite_eq_left lt,←isUnit_iff_ne_zero,isUnit_resultant_iff_isCoprime mon]
    exact ⟨fun h _ => h,fun h => h lt⟩
  simp [scalar,lt]

theorem exact_test (ne : p≠q) (po : Odd p) (odd : Odd q) :
    scalar p q≠0 ↔ (p<q → Normalized p q) := by
  rw [criterion odd,VariableOrbitSlopeNormalized.criterion ne.symm po odd]

theorem sound (ne : p≠q) (po : Odd p) (odd : Odd q) (ok : scalar p q≠0)
    (lt : p<q) : Sound p q :=
  VariableAwaySlope.sound ((exact_test ne po odd).mp ok lt) odd

omit hp in
theorem improves (odd : Odd q) (ok : VariableOrbitGeneralResultant.scalar p q≠0) :
    scalar p q≠0 :=
  (criterion odd).mpr fun lt =>
    ((VariableOrbitGeneralResultant.criterion odd).mp ok lt).of_isCoprime_of_dvd_right
      (gcd_dvd_left _ _)

#print axioms criterion
#print axioms exact_test
#print axioms sound
#print axioms improves

end
end Proofs.Beal.VariableOrbitFilteredScalar
