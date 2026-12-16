module

public import Proofs.Beal.VariableOrbitRayAuxDirect
public import Proofs.Beal.VariableScalarLift
import Mathlib.Tactic

/-! # Direct power tests for real virtual elements

The positive diagonal needs the extra multiplier 4 − δ. It suffices
to test it when the corresponding scalar congruence holds. -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftPrimary
open NumberField VariableRealFactor
open VariableOrbitRayAuxDirect (Virtual Test)
open VariableScalarLift (EqualException)
noncomputable section

/-- Rational unit residue modulo q² for an integral real virtual element. -/
def Primary (q : ℕ) (B : Type*) [Field B] : Prop :=
  ∀ u : O B, Virtual q u → ∀ r : ℤ, ¬ (q:ℤ) ∣ r →
    (q:O B)^2 ∣ u-(r:O B) → ∃ y : O B, u = y^q

variable {p q : ℕ} [Fact p.Prime] {B : Type*} [Field B] [NumberField B]
    {v : B} (hv : IsPrimitiveRoot v p)

/-- Restrict the power test to a specified multiplier in a real branch. -/
def AtFactor (q : ℕ) (H : O B) : Prop :=
  ∀ u : O B, Virtual q u → ∀ r : ℤ, ¬ (q:ℤ) ∣ r →
    (q:O B)^2 ∣ u-(r:O B) → ∀ {a b : ℤ}, IsCoprime a b →
    ∀ n : ℕ, (p:O B)^n * quadratic hv a b = H*u → ∃ y : O B, u = y^q

structure Tests (q : ℕ) : Prop where
  direct : Test hv q
  equal : ∀ e : ℕ, e=0 ∨ e=1 → EqualException p q e →
    AtFactor hv q (4-delta hv)

theorem Tests.axis (checks : Tests hv q) : AtFactor hv q 1 :=
  fun u hu r nr congr _ _ hab => checks.direct u hu r nr congr hab (Or.inl rfl)

theorem Primary.tests (h : Primary q B) : Tests hv q where
  direct := fun u hu r nr congr _ _ _ _ _ _ _ => h u hu r nr congr
  equal := fun _ _ _ u hu r nr congr _ _ _ _ _ => h u hu r nr congr

#print axioms Tests.axis
#print axioms Primary.tests

end
end Proofs.Beal.VariableOrbitShiftPrimary
