module

public import Proofs.Beal.VariableOrbitRankInfinityComplement
import Mathlib.Tactic

/-! # Visibility on a full real residue orbit -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinityVisibleRow
noncomputable section
set_option maxHeartbeats 2350000
set_option maxRecDepth 7400

open VariableFoldedMatrix
open VariableOrbitRankInfinityWeight (digit weight map_weight)
open VariableOrbitRankInfinityTest (Test)
open VariableOrbitRayShiftDouble (d d_frob d_inv)
open VariableOrbitRayUnitFold (vector)
open VariableOrbitRayUnitDual (Dual)
open VariableOrbitRayShiftOrbit (Full covers)
open VariableOrbitRankInfinityComplement (test_iff)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [CharP K q] [Finite K] {w : K}

theorem frobenius_digit (o : Bool) (w : K) (n : ℕ) :
    digit q o (w^(q^n)) = (digit q o w)^(q^n) := by
  change weight o (fun j => d q ((w^(q^n))^j)) =
    (iterateFrobenius K q n).toAddMonoidHom (weight o (fun j => d q (w^j)))
  rw [map_weight]
  refine congrArg (weight o) (funext fun j => ?_)
  rw [pow_right_comm w (q^n) j,d_frob]
  rfl

variable (odd : Odd q) (hw : IsPrimitiveRoot w p)
include hw odd

theorem inverse_digit (o : Bool) : digit q o w⁻¹=digit q o w := by
  unfold digit
  refine congrArg (weight o) (funext fun j => ?_)
  rw [inv_pow]
  by_cases dv : p ∣ j
  · rw [(hw.pow_eq_one_iff_dvd j).mpr dv,inv_one]
  · exact d_inv odd (hw.pow_of_coprime j (hp.out.coprime_iff_not_dvd.mpr dv).symm)

theorem propagate (full : Full p q) {o : Bool} (zero : digit q o w=0)
    (z : K) (hz : IsPrimitiveRoot z p) : digit q o z=0 := by
  obtain ⟨j,lt,eq⟩ := hw.eq_pow_of_pow_eq_one hz.pow_eq_one
  have pos : 0<j := by
    by_contra! e
    rw [show j=0 by omega,pow_zero] at eq
    exact hz.ne_one hp.out.one_lt eq.symm
  obtain ⟨n,e⟩ := covers hw full pos lt
  rw [eq] at e
  have a := frobenius_digit (q:=q) o w n
  rw [zero,zero_pow (pow_ne_zero _ hq.out.ne_zero)] at a
  rcases e with e|e
  · rwa [e] at a
  · rwa [e,inverse_digit odd hz] at a

theorem test (ne : p ≠ q) (big : 32<p) (full : Full p q)
    {D : DigitData p q} {L : ZMod p → ZMod q} {c : ZMod q}
    (dual : Dual (vector D) L c) (o : Bool) : Test q o w := by
  rw [test_iff hw odd big o]
  intro e
  exact VariableOrbitRankInfinityWeight.live hw dual ne odd big o
    (propagate odd hw full e)

#print axioms frobenius_digit
#print axioms inverse_digit
#print axioms propagate
#print axioms test

end
end Proofs.Beal.VariableOrbitRankInfinityVisibleRow
