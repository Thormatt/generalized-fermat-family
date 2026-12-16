module

public import Proofs.Beal.VariableOrbitProgressionFourier
public import Proofs.Beal.VariableOrbitSafeCriterion
import Mathlib.Tactic

/-! # A gcd of degree bounded by the right exponent -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProgressionDiagonal
open Polynomial VariableOrbitProgressionConvolution
open VariableOrbitProgressionTwist (base mixed gt)
open VariableOrbitProgressionFourier (short)
open VariableOrbitSafeParity (signed)
open VariableOrbitProgressionFamily (Linear)
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6400

variable {p q r : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (safe : p=2*r+1) (ro : Odd r) (large : q < p) (cls : (p:ZMod q)= -1)
    (odd : Odd q) {g : ZMod q} (hg : IsPrimitiveRoot g (q-1))

include safe ro large cls odd hg

/-- The signed-sum statement does not assume that r is prime or that q
generates the units modulo r. -/
theorem signed_iff :
    (signed r (A p q)≠0 ∧ ∀ t : ℕ, 1 < t → t < q-1 → Even t → signed r (B p q t)≠0) ↔
      IsCoprime (short p g) (X^((q-1)/2)-1) := by
  rw [VariableOrbitProgressionFourier.criterion safe ro large cls odd hg]
  simp only [base safe ro large cls odd,mixed safe ro large cls odd,mul_ne_zero_iff,
    and_iff_right (neg_ne_zero.mpr (two_ne odd))]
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

variable [Fact r.Prime] (ord : orderOf (q:ZMod r)=r-1)
include ord

theorem criterion : Linear p q ↔ IsCoprime (short p g) (X^((q-1)/2)-1) :=
  (VariableOrbitSafeCriterion.criterion safe ro ord large cls odd).trans
    (signed_iff safe ro large cls odd hg)

theorem gcd_criterion :
    Linear p q ↔ normalize (EuclideanDomain.gcd (short p g) (X^((q-1)/2)-1))=1 := by
  rw [normalize_eq_one,EuclideanDomain.gcd_isUnit_iff,criterion safe ro large cls odd hg ord]

#print axioms signed_iff
#print axioms criterion
#print axioms gcd_criterion
end
end Proofs.Beal.VariableOrbitProgressionDiagonal
