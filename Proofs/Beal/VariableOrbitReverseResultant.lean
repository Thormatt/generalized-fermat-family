module

public import Proofs.Beal.VariableOrbitReverseEvaluation
public import Proofs.Beal.VariableOrbitReverseValues
public import Proofs.Beal.VariableOrbitBernoulliResultant
import Mathlib.Tactic

/-! # Nonzero rational resultants for all odd Jacobi weights -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitReverseResultant
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial
open VariableOrbitBernoulliRows (form oddPart odd_red odd_monic form_red)
open VariableOrbitBernoulliParity (col)
variable {p q n : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}

def factor (g : (ZMod p)ˣ) (n : ℕ) : ℚ := resultant (oddPart p) (form g n)

theorem coprime (large : 2<p) (gen : orderOf g=p-1) (odd : Odd n) :
    IsCoprime (oddPart p) (form g n) := by
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ (oddPart p) (form g n)).mpr
  intro z
  by_cases zero : aeval z (oddPart p)=0
  · obtain ⟨χ,prim,o,values⟩ := VariableOrbitReverseCharacter.odd large gen
      (VariableOrbitReverseEvaluation.root.mp zero)
    right
    rw [VariableOrbitReverseEvaluation.evaluation gen χ values]
    exact VariableOrbitReverseValues.nonzero large prim o odd
  exact .inl zero

theorem nonzero (large : 2<p) (gen : orderOf g=p-1) (odd : Odd n) :
    factor g n ≠ 0 :=
  fun h => (resultant_eq_zero_iff.mp h).2 (coprime large gen odd)

theorem reduce [Fact q.Prime] (large : 2<p) (ne : p≠q) (odd : Odd n) (lt : n<q) :
    (¬(q:ℤ) ∣ (factor g n).num) ↔
      IsCoprime (X^((p-1)/2)+1) (col q g n) :=
  VariableOrbitBernoulliResultant.criterion odd_red (form_red ne odd.pos lt)
    (odd_monic large)

#print axioms coprime
#print axioms nonzero
#print axioms reduce

end
end Proofs.Beal.VariableOrbitReverseResultant
