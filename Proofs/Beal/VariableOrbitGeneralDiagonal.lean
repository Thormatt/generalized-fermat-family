module

public import Proofs.Beal.VariableOrbitGeneralWindow
public import Proofs.Beal.VariableOrbitProgressionDeterminant
import Mathlib.Tactic

/-! # The short determinant detects the signed rows in both prime orders -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitGeneralDiagonal
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial
open VariableOrbitUniversalAlgebra (A B)
open VariableOrbitUniversalCut (prime_ne)
open VariableOrbitGeneralTwist (base mixed)
open VariableOrbitGeneralIntervals (nz)
open VariableOrbitProgressionTwist (gt)
open VariableOrbitProgressionFourier (short)
open VariableOrbitProgressionConvolution (two_ne)
open VariableOrbitProgressionDeterminant (D coprime_iff)
open VariableOrbitSafeParity (signed)
variable {p q r : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (ne : p≠q) (safe : p=2*r+1) (ro : Odd r)
    (odd : Odd q) {g : ZMod q} (hg : IsPrimitiveRoot g (q-1))

include ne safe ro odd hg

/-- The signed-sum statement does not assume that r is prime or that q
generates the units modulo r. -/
theorem signed_iff :
    (signed r (A p q)≠0 ∧ ∀ t : ℕ, 1 < t → t < q-1 → Even t → signed r (B p q t)≠0) ↔
      IsCoprime (short p g) (X^((q-1)/2)-1) := by
  rw [VariableOrbitGeneralWindow.criterion ne safe ro odd hg]
  simp only [base ne safe ro odd,mixed ne safe ro odd,mul_ne_zero_iff,
    neg_ne_zero,and_iff_right (two_ne odd),and_iff_right (prime_ne ne),
    and_iff_right (nz ne r),and_iff_right (pow_ne_zero _ (neg_ne_zero.mpr (prime_ne ne)))]
  have size := gt odd
  obtain ⟨m,hm⟩ := odd
  constructor
  · rintro ⟨a,b⟩ j hj
    by_cases z : j=0
    · simpa only [z,mul_zero] using a
    have e := b (q-1-2*j) (by omega) (by omega) ⟨m-j,by omega⟩
    rwa [show q-1-(q-1-2*j)=2*j by omega] at e
  intro all
  constructor
  · simpa only [mul_zero] using all 0 (by omega)
  rintro t lo hi ⟨j,rfl⟩
  have e := all (m-j) (by omega)
  rwa [show 2*(m-j)=q-1-(j+j) by omega] at e

theorem determinant :
    (signed r (A p q)≠0 ∧ ∀ t : ℕ, 1 < t → t < q-1 → Even t → signed r (B p q t)≠0) ↔
      ¬ (q:ℤ) ∣ D p odd g :=
  (signed_iff ne safe ro odd hg).trans (coprime_iff p odd g)

#print axioms signed_iff
#print axioms determinant

end
end Proofs.Beal.VariableOrbitGeneralDiagonal
