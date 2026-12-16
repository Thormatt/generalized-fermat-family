module

public import Proofs.Beal.VariableOrbitBernoulliFinite
public import Proofs.Beal.VariableOrbitGeneralDiagonal
import Mathlib.Tactic

/-! # All signed Bernoulli coordinates by one interval twist -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBernoulliSign
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset MonoidAlgebra
open VariableOrbitProgressionConvolution (R M z pack coeff_pack two_unit two_ne)
open VariableOrbitUniversalCut (label prime_ne)
open VariableOrbitUniversalRows (partialSum)
open VariableOrbitUniversalAlgebra (A B C P)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "U" => (ZMod p)ˣ
local notation "F" => ZMod q
open VariableOrbitGeneralIntervals (sign nz index)
open VariableOrbitProgressionTwist (moment)
open VariableOrbitBernoulliFinite (row coordinate)
open VariableOrbitSafeParity (signed signed_sum eps)
open VariableOrbitProgressionDeterminant (D)
variable {r : ℕ} (ne : p≠q) (safe : p=2*r+1) (ro : Odd r) (odd : Odd q)
include ne safe ro odd

theorem formula (n : ℕ) :
    signed r (row p q n) = (-(p:F))^(n-1) * sign r ne * moment p q (n-1) := by
  have e := VariableOrbitGeneralTwist.sums ne safe ro odd (n-1)
  unfold index at e
  rw [signed_sum]
  simp only [coordinate,partialSum,neg_mul,mul_assoc,sum_neg_distrib,←mul_sum,e]
  ring

theorem nonzero (n : ℕ) :
    signed r (row p q n)≠0 ↔ moment p q (n-1)≠0 := by
  rw [formula ne safe ro odd,mul_ne_zero_iff,
    and_iff_right (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (prime_ne ne))) (nz ne r))]

theorem criterion {g : F} (hg : IsPrimitiveRoot g (q-1)) :
    (¬ (q:ℤ) ∣ D p odd g) ↔
      ∀ n : ℕ, 0<n → n<q → Odd n → signed r (row p q n)≠0 := by
  rw [←VariableOrbitProgressionDeterminant.coprime_iff,
    VariableOrbitGeneralWindow.criterion ne safe ro odd hg]
  simp only [nonzero ne safe ro odd]
  constructor
  · rintro h n lo hi ⟨k,hk⟩
    rw [show n-1=2*k by omega]
    exact h k (by obtain ⟨a,ha⟩ := odd;omega)
  intro h j hj
  have a := h (2*j+1) (by omega) (by omega) ⟨j,rfl⟩
  rwa [Nat.add_sub_cancel] at a

#print axioms formula
#print axioms nonzero
#print axioms criterion

end
end Proofs.Beal.VariableOrbitBernoulliSign
