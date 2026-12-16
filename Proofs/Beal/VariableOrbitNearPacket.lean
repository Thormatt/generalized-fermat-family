module

public import Proofs.Beal.VariableOrbitNearLate
public import Proofs.Beal.VariableOrbitShiftLateLift

/-! # Signed exclusion and multiples from the remaining rows -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitNearPacket

open VariableOrbitNearLate (Active)
open VariableOrbitRayAuxArtin (Laws)
open VariableOrbitReverseReduction (Late)
open VariableOrbitShiftLateLift (Divisible)
open VariableMultiples (Excluded)

theorem exclude {ε : ℝ} {p q : ℕ} [hp : Fact p.Prime] [Fact q.Prime]
    (laws : Laws) (active : Active ε p q) (late : Late p q ⌊(q:ℝ)^(1/2-ε)⌋₊) :
    Excluded p q ∧ Divisible p q := by
  obtain ⟨_,_,_,_,h,_,_,_,_,eq⟩ := active
  have excluded : Excluded p q := VariableOrbitShiftTwoLaws.integer laws h (eq.mpr late)
  refine ⟨excluded,?_⟩
  intro A W C x y z a b c sig e
  exact VariableMultiples.multiples excluded (hp.out.odd_of_ne_two h.away.odd.ne') a b c sig e

#print axioms exclude

end Proofs.Beal.VariableOrbitNearPacket
