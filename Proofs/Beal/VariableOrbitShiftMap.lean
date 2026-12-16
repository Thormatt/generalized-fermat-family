module

public import Proofs.Beal.VariableOrbitShiftConjugate
import Mathlib.Tactic

/-! # Map the fixed-field graph to a pair of conjugate local points -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftMap
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial VariableCover VariableMumford VariableLocalization
open VariableAwayFields (Range k j mem_fixed)
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E] (h : Range p q)
local notation "F" => k E h
local notation "τ₀" => j E h
local notation "ι" => algebraMap F E

open VariableOrbitShiftConjugate (u v pair)

variable (d : k E h) [IsDedekindDomain (Cover q d)] (x y : E)
    {L : Type*} [Field L] [CharZero L] (f : E →+* L) {D : L}
    [IsDedekindDomain (Cover q D)]

omit [CharZero L] in
private theorem quadratic :
    (u E h x).map (f.comp ι)=(X-C (f x))*(X-C (f (τ₀ x))) := by
  simp only [u,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
    map_X,map_C,RingHom.comp_apply]
  change X^2-C (f (x+τ₀ x))*X+C (f (x*τ₀ x))=_
  rw [map_add,map_mul,map_add,map_mul]
  ring

omit [CharZero L] in
private theorem line (ne : τ₀ x≠x) :
    ((v E h x y).map (f.comp ι)).eval (f x) = f y ∧
    ((v E h x y).map (f.comp ι)).eval (f (τ₀ x)) = f (τ₀ y) := by
  simp only [v,Polynomial.map_add,Polynomial.map_mul,map_X,map_C,RingHom.comp_apply,
    eval_add,eval_mul,eval_X,eval_C,←map_mul,←map_add]
  have nz := sub_ne_zero.mpr (Ne.symm ne)
  constructor
  · apply congrArg f
    change (y-τ₀ y)/(x-τ₀ x)*x+(x*τ₀ y-τ₀ x*y)/(x-τ₀ x)=y
    field_simp
    ring
  apply congrArg f
  change (y-τ₀ y)/(x-τ₀ x)*τ₀ x+(x*τ₀ y-τ₀ x*y)/(x-τ₀ x)=τ₀ y
  field_simp
  ring

/-- For the Witt disk, take f to be the map of the ambient cyclotomic field.
The composite on the left is its restriction to the fixed field. -/
theorem image (ne : τ₀ x ≠ x) (f : E →+* L) (m : f (ι d)=D)
    (cv : (f x)^q = (f y)^2-D) (cv' : (f (τ₀ x))^q = (f (τ₀ y))^2-D) :
    classMap q (f.comp ι) (d:=d) m (pair E h d x y) =
      pointIdealClass (f x) (f y) cv * pointIdealClass (f (τ₀ x)) (f (τ₀ y)) cv' := by
  rw [pair,VariableOrbitShiftGraph.mapped]
  obtain ⟨e,e'⟩ := line E h x y f ne
  exact VariableOrbitShiftGraph.split (f.injective.ne ne) cv cv' (quadratic E h x f) e e'

#print axioms image

end
end Proofs.Beal.VariableOrbitShiftMap
