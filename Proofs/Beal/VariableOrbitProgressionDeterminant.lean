module

public import Proofs.Beal.VariableOrbitCirculantPolynomial
public import Proofs.Beal.VariableOrbitProgressionDiagonal
import Mathlib.Tactic

/-! # Integral determinant of the quadratic character intervals -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProgressionDeterminant
open Polynomial VariableOrbitProgressionConvolution
open VariableOrbitProgressionTwist (gt)
open VariableOrbitProgressionFourier (short)
open VariableOrbitSafeIntervals (window)
open VariableOrbitSafeParity (signed)
open VariableOrbitProgressionFamily (Linear)
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6400

variable {p q r : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

theorem size (odd : Odd q) : NeZero ((q-1)/2) :=
  ⟨by have := gt odd; omega⟩

/-- The first column is indexed by the first (q−1)/2 powers of g.
The determinant is integral, before reducing any sums modulo q. -/
def D (p : ℕ) [Fact p.Prime] (odd : Odd q) (g : ZMod q) : ℤ :=
  let := size odd
  (Matrix.circulant (fun i : ZMod ((q-1)/2) => window q p (g^i.val).val)).det

theorem coprime_iff (p : ℕ) [Fact p.Prime] (odd : Odd q) (g : ZMod q) :
    IsCoprime (short p g) (X^((q-1)/2)-1) ↔ ¬ (q:ℤ) ∣ D p odd g := by
  let := size odd
  exact VariableOrbitCirculantPolynomial.integral ((q-1)/2) (fun i => window q p (g^i).val) q

theorem gcd_iff (p : ℕ) [Fact p.Prime] (odd : Odd q) (g : ZMod q) :
    normalize (EuclideanDomain.gcd (short p g) (X^((q-1)/2)-1))=1 ↔ ¬ (q:ℤ) ∣ D p odd g := by
  rw [normalize_eq_one,EuclideanDomain.gcd_isUnit_iff,coprime_iff p odd g]

variable (safe : p=2*r+1) (ro : Odd r) (large : q < p) (cls : (p:ZMod q)= -1)
    (odd : Odd q) {g : ZMod q} (hg : IsPrimitiveRoot g (q-1))
include safe ro large cls odd hg

theorem signed_iff :
    (signed r (A p q)≠0 ∧ ∀ t : ℕ, 1 < t → t < q-1 → Even t → signed r (B p q t)≠0) ↔
      ¬ (q:ℤ) ∣ D p odd g :=
  (VariableOrbitProgressionDiagonal.signed_iff safe ro large cls odd hg).trans
    (coprime_iff p odd g)

variable [Fact r.Prime] (ord : orderOf (q:ZMod r)=r-1)
include ord

theorem criterion : Linear p q ↔ ¬ (q:ℤ) ∣ D p odd g :=
  (VariableOrbitProgressionDiagonal.criterion safe ro large cls odd hg ord).trans
    (coprime_iff p odd g)

#print axioms gcd_iff
#print axioms signed_iff
#print axioms criterion
end
end Proofs.Beal.VariableOrbitProgressionDeterminant
