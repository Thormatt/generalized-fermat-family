module

public import Proofs.Beal.VariableOrbitBernoulliEven
import Mathlib.Tactic

/-! # Exact polynomial support in every Bernoulli degree -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBernoulliParity
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial Finset
open VariableOrbitGroupPolynomial (ev repr ev_repr)
open VariableOrbitProgressionConvolution (R M z two_ne)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "U" => (ZMod p)ˣ
local notation "F" => ZMod q
variable (large : 2<p) (odd : Odd q) {g : (ZMod p)ˣ} (hg : orderOf g=p-1)


open VariableOrbitBernoulliFinite (row)
open VariableOrbitBernoulliEven (H)
open VariableOrbitBernoulliLinear (Degrees)
open VariableOrbitProgressionFamily (Linear)

def oddSet (q : ℕ) : Finset ℕ := (Ico 1 q).filter Odd

def col (q : ℕ) [Fact q.Prime] (g : (ZMod p)ˣ) (n : ℕ) : (ZMod q)[X] :=
  VariableOrbitGroupPolynomial.repr (p-1) g (row p q n)

def Test (q : ℕ) [Fact q.Prime] (g : (ZMod p)ˣ) : Prop :=
  (p:ZMod q) ≠ 1 ∧ IsCoprime (H p q) (col q g (q-1)) ∧
  ∀ n ∈ oddSet q, IsCoprime (X^((p-1)/2)+1) (col q g n)

include large odd hg

theorem degrees : Degrees p q ↔ Test q g := by
  unfold Degrees Test
  apply and_congr_right
  intro cls
  rw [VariableOrbitBernoulliEven.criterion large odd hg cls,isCoprime_comm]
  apply and_congr_right'
  simp only [oddSet,mem_filter,mem_Ico,VariableOrbitBernoulliOdd.criterion large odd hg,col]
  constructor
  · exact fun f n h => (f n h.1.1 h.1.2 h.2).symm
  · exact fun f n lo hi o => (f n ⟨⟨lo,hi⟩,o⟩).symm

theorem criterion (ne : p≠q) : Linear p q ↔ Test q g :=
  (VariableOrbitBernoulliLinear.criterion ne large odd).trans (degrees large odd hg)

#print axioms degrees
#print axioms criterion

end
end Proofs.Beal.VariableOrbitBernoulliParity
