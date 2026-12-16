module

public import Proofs.Beal.VariableOrbitProgressionDeterminant
public import Proofs.Beal.VariableOrbitProgressionAll
public import Proofs.Beal.VariableOrbitSafeRows
public import Proofs.Beal.VariableOrbitSafeNecessary
import Mathlib.Tactic

/-! # Small determinant and full polynomial test for order of index one or two -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProgressionCompressed
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitProgressionDeterminant (D)
open VariableOrbitSafeHalf (Varies)
open VariableOrbitProgressionConvolution (A B C)
open VariableOrbitProgressionFamily (Linear Automatic)
open VariableOrbitProgressionCriterion (Pass)
open VariableOrbitJacobiInterior (Laws)
open VariableMultiples (Excluded)

variable {p q r : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [hr : Fact r.Prime]
    (safe : p=2*r+1) (ro : Odd r) (large : q<p) (cls : (p:ZMod q)= -1)
    (odd : Odd q) {g : ZMod q} (hg : IsPrimitiveRoot g (q-1))
include safe ro large cls odd hg

theorem criterion (ord : orderOf (q:ZMod r)=r-1) : Pass p q ↔ ¬(q:ℤ) ∣ D p odd g :=
  (VariableOrbitProgressionPolynomial.exact_test large cls odd).trans
    (VariableOrbitProgressionDeterminant.criterion safe ro large cls odd hg ord)

theorem integer (ord : orderOf (q:ZMod r)=r-1) (laws : Laws) (a : Automatic p q)
    (test : ¬(q:ℤ) ∣ D p odd g) : Excluded p q :=
  VariableOrbitProgressionCriterion.general laws a cls
    ((criterion safe ro large cls odd hg ord).mpr test)

variable (ord : orderOf (q:ZMod r)=(r-1)/2) {u : ℕ} (uo : Odd u)
    (switch : (u:ZMod r)^((r-1)/2)= -1)
    (base : Varies u (A p q)) (real : Varies u (C p q))
    (mixed : ∀ t : ℕ, 1<t → t<q-1 → Even t → Varies u (B p q t))
include ord uo switch base real mixed

theorem half : Linear p q ↔ ¬(q:ℤ) ∣ D p odd g :=
  (VariableOrbitSafeRows.criterion safe ro ord large cls odd uo switch base real mixed).trans
    (VariableOrbitProgressionDeterminant.signed_iff safe ro large cls odd hg)

theorem half_gcd : Pass p q ↔ ¬(q:ℤ) ∣ D p odd g :=
  (VariableOrbitProgressionPolynomial.exact_test large cls odd).trans
    (half safe ro large cls odd hg ord uo switch base real mixed)

theorem half_integer (laws : Laws) (a : Automatic p q)
    (test : ¬(q:ℤ) ∣ D p odd g) : Excluded p q :=
  VariableOrbitProgressionCriterion.general laws a cls
    ((half_gcd safe ro large cls odd hg ord uo switch base real mixed).mpr test)

#print axioms criterion
#print axioms integer
#print axioms half
#print axioms half_gcd
#print axioms half_integer

end
end Proofs.Beal.VariableOrbitProgressionCompressed
