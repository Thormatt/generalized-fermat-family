module

public import Proofs.Beal.VariableOrbitBernoulliParity
public import Proofs.Beal.VariableOrbitBernoulliResultant
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

/-! # Two parity factors and the rational Bernoulli forms -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBernoulliRows
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial Finset
open VariableOrbitBernoulliIntegral (Red)
open VariableOrbitBernoulliPolynomial (RedPoly)
open VariableOrbitBernoulliRational (entry rational)
open VariableOrbitBernoulliEven (H)
open VariableOrbitBernoulliParity (col oddSet Test)
variable {p q : ℕ} [hq : Fact q.Prime] {g : (ZMod p)ˣ}

def evenPart (p : ℕ) : ℚ[X] := ∑ i ∈ range ((p-1)/2), X^i

def oddPart (p : ℕ) : ℚ[X] := X^((p-1)/2)+1

def form (g : (ZMod p)ˣ) (n : ℕ) : ℚ[X] :=
  ∑ i ∈ range (p-1), C (entry p n ((g^i : (ZMod p)ˣ) : ZMod p).val) * X^i

theorem even_monic (large : 2<p) : (evenPart p).Monic :=
  monic_geom_sum_X (by omega : (p-1)/2≠0)

theorem odd_monic (large : 2<p) : (oddPart p).Monic := by
  simpa only [oddPart,C_1] using monic_X_pow_add_C (1:ℚ) (by omega : (p-1)/2≠0)

theorem even_red : RedPoly q (evenPart p) (H p q) := by
  unfold evenPart H
  exact RedPoly.sum _ fun i _ => RedPoly.X.pow i

theorem odd_red : RedPoly q (oddPart p) (X^((p-1)/2)+1) :=
  (RedPoly.X.pow _).add RedPoly.one

theorem form_red [Fact p.Prime] {n : ℕ} (ne : p≠q) (pos : 0<n) (lt : n<q) :
    RedPoly q (form g n) (col q g n) := by
  unfold form col VariableOrbitGroupPolynomial.repr
  exact RedPoly.sum _ fun i _ =>
    (RedPoly.C (rational ne pos lt (g^i))).mul (RedPoly.X.pow i)

#print axioms even_monic
#print axioms odd_monic
#print axioms even_red
#print axioms odd_red
#print axioms form_red

end
end Proofs.Beal.VariableOrbitBernoulliRows
