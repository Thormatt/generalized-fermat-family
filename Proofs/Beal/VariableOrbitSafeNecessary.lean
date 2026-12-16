module

public import Proofs.Beal.VariableOrbitProgressionDeterminant
public import Proofs.Beal.VariableOrbitProgressionCriterion
public import Proofs.Beal.VariableOrbitSafeCubic
import Mathlib.Tactic

/-! # A necessary character determinant with no assumption on the conductor order -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSafeNecessary
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitProgressionConvolution
open VariableOrbitSafeParity (signed target product)
open VariableOrbitProgressionFamily (Linear)
open VariableOrbitProgressionCriterion (Pass)
open VariableOrbitProgressionDeterminant (D)
open VariableOrbitCompositeFamily (Tests)

variable {p q r : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (decomp : p=2*r+1) (ro : Odd r) (large : q<p) (cls : (p:ZMod q)= -1) (odd : Odd q)

include decomp ro odd
theorem nonzero {f : R p q} (h : f∣M p q) : signed r f≠0 := by
  rintro zero
  obtain ⟨g,e⟩ := h
  have a := target (q:=q) decomp ro
  rw [e,product decomp,zero,zero_mul] at a
  exact two_ne odd a.symm

include cls large

theorem sums (l : Linear p q) :
    signed r (A p q)≠0 ∧ ∀ t : ℕ, 1<t → t<q-1 → Even t → signed r (B p q t)≠0 := by
  obtain ⟨a,_,m⟩ := (VariableOrbitProgressionProduct.linear large cls odd).mp l
  refine ⟨nonzero decomp ro odd a,fun t lo hi ev => nonzero decomp ro odd ?_⟩
  exact m t (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨lo,hi⟩,ev⟩)

variable {g : ZMod q} (hg : IsPrimitiveRoot g (q-1))
include hg

theorem obstruction (l : Linear p q) : ¬ (q:ℤ) ∣ D p odd g :=
  (VariableOrbitProgressionDeterminant.signed_iff decomp ro large cls odd hg).mp
    (sums decomp ro large cls odd l)

theorem no_test (bad : (q:ℤ) ∣ D p odd g) : ¬Tests p q := by
  intro t
  exact obstruction decomp ro large cls odd hg
    ⟨t.weights,t.common.digits,fun _ => t.common.table⟩ bad

theorem no_gcd (bad : (q:ℤ) ∣ D p odd g) : ¬Pass p q := fun ok =>
  obstruction decomp ro large cls odd hg
    ((VariableOrbitProgressionPolynomial.exact_test large cls odd).mp ok) bad

#print axioms sums
#print axioms obstruction
#print axioms no_test
#print axioms no_gcd

end
end Proofs.Beal.VariableOrbitSafeNecessary
