module

public import Proofs.Beal.VariableOrbitBernoulliNorm
import Mathlib.Tactic

/-! # A rational numerator criterion for arbitrary distinct odd primes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBernoulliNumerator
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
open VariableOrbitBernoulliNorm (value residue reduction)
open VariableOrbitProgressionFamily (Linear)

theorem primitive (p : ℕ) [Fact p.Prime] : ∃ g : (ZMod p)ˣ, orderOf g=p-1 := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hg
  exact ⟨g,hg⟩

def B (p q : ℕ) [Fact p.Prime] : ℚ := value q (primitive p).choose

variable (large : 2<p) (ne : p≠q) (odd : Odd q)
include large

theorem test : residue q g≠0 ↔ Test q g := by
  have even : (H p q).Monic := even_red.monic (even_monic large)
  have minus : (X^((p-1)/2)+1 : (ZMod q)[X]).Monic := odd_red.monic (odd_monic large)
  unfold Test residue
  rw [mul_ne_zero_iff,mul_ne_zero_iff,sub_ne_zero,prod_ne_zero_iff,and_assoc]
  simp only [←isUnit_iff_ne_zero, isUnit_resultant_iff_isCoprime even,
    isUnit_resultant_iff_isCoprime minus]

include ne odd

theorem criterion (hg : orderOf g=p-1) :
    (¬(q:ℤ)∣(value q g).num) ↔ Linear p q := by
  rw [VariableOrbitBernoulliDeterminant.nonzero (reduction large ne),test large,
    VariableOrbitBernoulliParity.criterion large odd hg ne]

theorem single : (¬(q:ℤ)∣(B p q).num) ↔ Linear p q :=
  criterion large ne odd (primitive p).choose_spec

omit odd in
theorem unit : ((B p q).den:ZMod q)≠0 :=
  (VariableOrbitBernoulliNorm.numerator (g:=(primitive p).choose) large ne).2

#print axioms primitive
#print axioms test
#print axioms criterion
#print axioms single
#print axioms unit

end
end Proofs.Beal.VariableOrbitBernoulliNumerator
