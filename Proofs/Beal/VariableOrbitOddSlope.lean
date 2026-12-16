module

public import Proofs.Beal.VariableOrbitOddSlopeDegree
import Mathlib.Tactic

/-! # An orbit of proportional Frobenius products forces the slope equation -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddSlope
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial Finset
open VariableOrbitOddSlopeDegree (part)
variable {R I : Type*} [CommRing R] [Nontrivial R] {q : ℕ} [hq : Fact q.Prime]

/-- If the two Frobenius products are proportional over sufficiently
many distinct labels modulo q² then the cross difference vanishes at z.
The coordinates at z do not have to be units here. -/
theorem equal (odd : Odd q) {a b : ℤ} (cop : IsCoprime a b)
    (z : R) (s : Finset I) (w : I → R) (size : 2*q < s.card)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime ((q:R)^2) (w i-w j))
    (root : ∀ i ∈ s, (q:R)^2 ∣
      (part q (a:R) b).eval (w i) * (part q (b:R) a).eval z -
      (part q (b:R) a).eval (w i) * (part q (a:R) b).eval z) :
    (q:R)^2 ∣ (part q (a:R) b).eval z - (part q (b:R) a).eval z := by
  let A := part q (a:R) b
  let B := part q (b:R) a
  let P := A * C (B.eval z) - B * C (A.eval z)
  have small : P.natDegree < s.card := by
    apply lt_of_le_of_lt _ size
    exact (natDegree_sub_le _ _).trans (max_le
      ((natDegree_mul_C_le _ _).trans (VariableOrbitOddSlopeDegree.degree _ _ _))
      ((natDegree_mul_C_le _ _).trans (VariableOrbitOddSlopeDegree.degree _ _ _)))
  have zero : ∀ i ∈ s, (q:R)^2 ∣ P.eval (w i) := by
    simpa only [P,A,B,eval_sub,eval_mul,eval_C] using root
  obtain ⟨x,hx,unit⟩ := VariableOrbitOddSlopeDegree.anchor (R:=R) odd cop
  have all := VariableOrbitRayAuxSparse.extend s P small sep zero x
  simp only [P,A,B,eval_sub,eval_mul,eval_C,←hx,←mul_sub] at all
  exact dvd_sub_comm.mp (unit.dvd_of_dvd_mul_left all)

#print axioms equal

end
end Proofs.Beal.VariableOrbitOddSlope
