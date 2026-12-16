module

public import Proofs.Beal.VariableOrbitUniversalTrace
public import Proofs.Beal.VariableOrbitUniversalScalar
public import Proofs.Beal.VariableOrbitRayShiftLarge
import Mathlib.Tactic

/-! # The three exceptional Fermat lines and the exact short-orbit reduction -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitUniversalLocal
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField
open VariableOrbitRayShiftScalar (fermat)
open VariableOrbitUniversalScalar (axis diagonal ramified)
open VariableOrbitProgressionFamily (Linear)
open VariableOrbitUniversalTrace (Pass)
open VariableOrbitUniversalCyclotomic (Visible)
open VariableOrbitJacobiAxisFold (score)
open VariableRealFactor (delta)
open VariableDiagonalSieve (DiagonalSieve)
open VariableSlopeSieve (RamifiedSieve)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "Q" => ZMod q
local notation "d₀" => orderOf (q:ZMod p)

section
variable {K : Type*} [Field K] [NumberField K] {z : K} (hz : IsPrimitiveRoot z p)

structure Sieve (q : ℕ) : Prop where
  equal : (fermat 2 q:ZMod q)=0 → DiagonalSieve hz q
  away : (fermat p q:ZMod q)=0 → RamifiedSieve hz q 1
  both : ((p:ZMod q)-1)*fermat 2 q+(p:ZMod q)*fermat p q=0 →
    RamifiedSieve hz q (4-delta hz)

theorem sieve (ne : p≠q) (odd : Odd q) (large : 2<p) (l : Linear p q) :
    VariableDiagonalSieve.Tests hz q ↔ Sieve hz q := by
  have cls := VariableOrbitUniversalOrder.necessary large odd l
  have cop : q.Coprime (p-1) := by
    rw [hq.out.coprime_iff_not_dvd,←ZMod.natCast_eq_zero_iff,Nat.cast_sub hp.out.one_le,
      Nat.cast_one]
    exact sub_ne_zero.mpr cls
  constructor
  · intro t
    exact ⟨fun a => t.diagonal ((diagonal odd cls).mpr a),
      fun a => t.axis ((axis ne).mpr a),
      fun a => t.ramified ((ramified ne odd).mpr a)⟩
  intro t
  exact ⟨cop, fun a => t.equal ((diagonal odd cls).mp a),
    fun a => t.away ((axis ne).mp a), fun a => t.both ((ramified ne odd).mp a)⟩
end

variable (h : VariableAwayFields.Range p q) (odd : Odd q)

/-- Only short nontransitive orbits, or short orbits at p=5, can
require further visibility data once the other rows are known. -/
theorem reduced :
    Pass p q ↔ Linear p q ∧ (∃ y : ZMod p, score q d₀ y≠0) ∧
      (d₀ < q → (7≤p → 2*d₀≠p-1) → Visible h odd) := by
  rw [VariableOrbitUniversalTrace.exact_test h odd]
  constructor
  · exact fun ⟨⟨l,v⟩,a⟩ => ⟨l,a,fun _ _ => v⟩
  rintro ⟨l,a,v⟩
  refine ⟨⟨l,?_⟩,a⟩
  have degree : Odd d₀ := by
    obtain ⟨y,ok⟩ := a
    exact Nat.not_even_iff_odd.mp fun ev => ok (VariableOrbitJacobiAxisFold.even ev y)
  intro br w hw
  by_cases lt : d₀ < q
  · by_cases bad : 7≤p → 2*d₀≠p-1
    · exact v lt bad br hw
    push Not at bad
    obtain ⟨D,A,c,t⟩ := l.digits
    exact VariableOrbitRayShiftDual.of_degree h br odd hw bad.1 degree bad.2 t
  exact VariableOrbitRayShiftLarge.visible h br odd hw degree (le_of_not_gt lt)

#print axioms sieve
#print axioms reduced

end
end Proofs.Beal.VariableOrbitUniversalLocal
