module

public import Proofs.Beal.VariableOrbitProgressionExceptions
public import Proofs.Beal.VariableOrbitProgressionCriterion
import Mathlib.Tactic

/-! # All nonexceptional reciprocal lifts yield infinitely many candidates -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProgressionLifts
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitProgressionExceptions (reduction)
open VariableOrbitProgressionFamily (Automatic Linear)
open VariableOrbitProgressionCriterion (Pass)
open VariableOrbitJacobiInterior (Laws)
open VariableMultiples (Excluded)
variable {q : ℕ} [hq : Fact q.Prime] {x : ZMod (q^2)}
  (large : 5 ≤ q) (red : reduction q x= -1)
local notation "F" => (2:ZMod (q^2))^(q-1)

/-- A single residue x modulo q² fixes all scalar tests.
The hypotheses on x are independent of the conductor to be produced. -/
def Candidates (q : ℕ) [Fact q.Prime] (x : ZMod (q^2)) : Set ℕ :=
  {p | ∃ _ : Fact p.Prime, (p:ZMod (q^2))=x ∧ p%8=7 ∧ Automatic p q ∧
    (Pass p q ↔ Linear p q)}

include large red

theorem necessary {p : ℕ} (h : p ∈ Candidates q x) : F≠1 ∧ x≠ -1 ∧ x≠ -(F^2) := by
  obtain ⟨_,eq,_,a,_⟩ := h
  have cls : (p:ZMod q)= -1 := by rw [←map_natCast (reduction q),eq,red]
  rw [←eq]
  exact (VariableOrbitProgressionExceptions.criterion (by omega) cls).mp a.scalars

theorem unbounded (h : F≠1 ∧ x≠ -1 ∧ x≠ -(F^2)) (n : ℕ) :
    ∃ p ∈ Candidates q x, n < p := by
  have big : 2<q := by omega
  obtain ⟨ℓ,hℓ,lo,hi⟩ := VariableOrbitProgressionBertrand.pick large
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨p,hp,gt,lt,mod,eq,vals⟩ := VariableOrbitPrimeProgression.prime large lo hi
    (VariableOrbitProgressionExceptions.unit red) (max n (q^(q-2)))
  have mod4 : p%4=3 := by omega
  have cls : (p:ZMod q)= -1 := by rw [←map_natCast (reduction q),eq,red]
  have degree := VariableOrbitProgressionOrder.odd big lt mod4 cls
  have odd := hq.out.odd_of_ne_two big.ne'
  have size := VariableOrbitRayShiftLarge.enough odd degree (by omega)
  have axis := VariableOrbitProgressionScore.visible large mod4 degree hℓ.pos lo vals
  have scalars := (VariableOrbitProgressionExceptions.criterion big cls).mpr
    (by rw [eq]; exact h)
  exact ⟨p,⟨hp,eq,mod,⟨large,lt,scalars,degree,size,axis⟩,
    VariableOrbitProgressionPolynomial.exact_test lt cls odd⟩,by omega⟩

theorem infinite_iff : (Candidates q x).Infinite ↔ F≠1 ∧ x≠ -1 ∧ x≠ -(F^2) := by
  constructor
  · intro inf
    obtain ⟨_,h⟩ := inf.nonempty
    exact necessary large red h
  intro h
  exact Set.infinite_iff_exists_gt.mpr (unbounded large red h)

theorem empty_or_infinite : Candidates q x=∅ ∨ (Candidates q x).Infinite := by
  rcases (Candidates q x).eq_empty_or_nonempty with eq | ⟨_,h⟩
  · exact .inl eq
  exact .inr ((infinite_iff large red).mpr (necessary large red h))

omit large in
theorem integer (laws : Laws) {p : ℕ} [Fact p.Prime]
    (h : p ∈ Candidates q x) (ok : Pass p q) : Excluded p q := by
  obtain ⟨_,eq,_,a,_⟩ := h
  have cls : (p:ZMod q)= -1 := by rw [←map_natCast (reduction q),eq,red]
  intro u v w
  exact VariableOrbitProgressionCriterion.general laws a cls ok

#print axioms necessary
#print axioms unbounded
#print axioms infinite_iff
#print axioms empty_or_infinite
#print axioms integer

end
end Proofs.Beal.VariableOrbitProgressionLifts
