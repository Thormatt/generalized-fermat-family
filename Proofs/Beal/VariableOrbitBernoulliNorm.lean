module

public import Proofs.Beal.VariableOrbitBernoulliRows
public import Proofs.Beal.VariableOrbitBernoulliScale
import Mathlib.Tactic

/-! # Combine both parity resultants over the rationals -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBernoulliNorm
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial Finset
open VariableOrbitBernoulliIntegral (Red)
open VariableOrbitBernoulliPolynomial (RedPoly)
open VariableOrbitBernoulliRational (entry rational)
open VariableOrbitBernoulliEven (H)
open VariableOrbitBernoulliParity (col oddSet Test)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] {g : (ZMod p)ˣ}
open VariableOrbitBernoulliRows
open VariableOrbitBernoulliResultant (reduce)

def value (q : ℕ) (g : (ZMod p)ˣ) : ℚ :=
  ((p:ℚ)-1) * resultant (evenPart p) (form g (q-1)) *
    ∏ n ∈ oddSet q, resultant (oddPart p) (form g n)

def residue (q : ℕ) [Fact q.Prime] (g : (ZMod p)ˣ) : ZMod q :=
  ((p:ZMod q)-1) * resultant (H p q) (col q g (q-1)) *
    ∏ n ∈ oddSet q, resultant (X^((p-1)/2)+1) (col q g n)

variable (large : 2<p) (ne : p≠q)
include large ne

theorem reduction : Red q (value q g) (residue q g) := by
  have hq' := hq.out.two_le
  unfold value residue
  refine Red.mul (Red.mul ((Red.natCast p).sub Red.one)
    (reduce even_red (form_red ne (by omega) (by omega)) (even_monic large))) ?_
  apply VariableOrbitBernoulliScale.reduce_prod
  intro n hn
  have ⟨lo,hi⟩ := mem_Ico.mp (mem_filter.mp hn).1
  exact reduce odd_red (form_red ne lo hi) (odd_monic large)

theorem numerator :
    ((value q g).num : ZMod q) = residue q g * (value q g).den ∧
    ((value q g).den : ZMod q) ≠ 0 :=
  VariableOrbitBernoulliDeterminant.num (reduction large ne)

#print axioms reduction
#print axioms numerator

end
end Proofs.Beal.VariableOrbitBernoulliNorm
