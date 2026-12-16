module

public import Proofs.Beal.VariableOrbitShiftGCD
public import Proofs.Beal.VariableOrbitRayShiftLarge
import Mathlib.Tactic

/-! # Remove the visibility factors on sufficiently long or full odd orbits -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftLong
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial
open VariableOrbitShiftChecklist (Range Tests)
open VariableOrbitShiftGCD (Pass)
open VariableOrbitUniversalPolynomial (F)
open VariableOrbitBernoulliLinear (Degrees)
open VariableOrbitJacobiInterior (Laws)
open VariableMultiples (Excluded)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "U" => (ZMod p)ˣ
local notation "d" => orderOf (q:ZMod p)

def Long (p q : ℕ) [Fact p.Prime] : Prop :=
  q ≤ orderOf (q:ZMod p) ∨ 2*orderOf (q:ZMod p)=p-1

def Short (p q : ℕ) [Fact p.Prime] [Fact q.Prime] : Prop :=
  ∃ g : (ZMod p)ˣ, normalize (EuclideanDomain.gcd (F q g) (X^(p-1)-1))=1

theorem rows (h : Range p q) (size : Long p q) : Pass p q ↔ Degrees p q := by
  rw [VariableOrbitShiftGCD.rows h]
  refine ⟨And.left,fun rows => ⟨rows,?_⟩⟩
  intro br w hw
  rcases size with many|full
  · exact VariableOrbitRayShiftLarge.visible h.away br h.odd hw h.degree many
  have lin := (VariableOrbitBernoulliLinear.criterion h.ne h.away.odd h.odd).mpr rows
  obtain ⟨D,A,c,dual⟩ := lin.digits
  exact VariableOrbitRayShiftDual.of_degree h.away br h.odd hw h.left h.degree full dual

theorem reduced (h : Range p q) (size : Long p q) : Short p q ↔ Pass p q := by
  rw [rows h size,←VariableOrbitBernoulliLinear.criterion h.ne h.away.odd h.odd]
  constructor
  · rintro ⟨g,ok⟩
    exact ((VariableOrbitUniversalPolynomial.gcd_criterion h.ne h.away.odd h.odd g).mp ok).2
  intro l
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=U)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hg
  exact ⟨g,(VariableOrbitUniversalPolynomial.gcd_criterion h.ne h.away.odd h.odd g).mpr ⟨hg,l⟩⟩

theorem integer (laws : Laws) (h : Range p q) (size : Long p q) (pass : Short p q) :
    Excluded p q :=
  VariableOrbitShiftGCD.integer laws h ((reduced h size).mp pass)

#print axioms rows
#print axioms reduced
#print axioms integer

end
end Proofs.Beal.VariableOrbitShiftLong
