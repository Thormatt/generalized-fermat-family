module

public import Proofs.Beal.VariableOrbitOddNormalize
import Mathlib.Tactic

/-! # Every reading of the normalized quotient satisfies all Jacobi powers -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddAntisymmetric
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial NumberField
open VariableOrbitOddHarmonic (slope last)
open VariableOrbitOddHomogeneous (diff)
open VariableOrbitOddSlopeDegree (part)
open VariableOrbitOddMoment (digit Reads Power)
open VariableOrbitOddCanonical (index valid)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCMField K] [IsCyclotomicExtension {p} ℚ K]
    {z : K} (hz : IsPrimitiveRoot z p) (lt : q<p) (hl : 2<q)
    {R : Type*} [Field R] [Algebra (ZMod q) R] {a b c A B : ℤ}
    (nz : (a:ZMod q) ≠ 0) (ea : a^q-a=q*A) (eb : b^q-b=q*B)
    (hgcd : Int.gcd (Int.gcd a b) c = 1) (he : a^p+b^p=c^q) (hc : c≠0)

include hz lt hl nz ea eb hgcd he hc
theorem power {F : ℕ → ZMod q}
    (read : Reads R p (slope q a b) (last q a b A B) F) : Power R p F := by
  intro w hw
  have ann := VariableOrbitOddResidue.weighted hz hw lt hl hgcd he hc
    (VariableOrbitOddHomogeneous.cross ea eb)
  refine Eq.trans (Finset.sum_congr rfl ?_) ann
  intro i _
  have prim := hw.pow_of_coprime (index i) (ZMod.val_coe_unit_coprime i⁻¹)
  have den := VariableOrbitOddResidue.nonzero hz prim lt
    (VariableQuotient.coprime_inputs hp.out.ne_zero hgcd he)
  exact congrArg (fun x => ((i:ZMod p).val:R)*x) ((read _ prim).trans
    (VariableOrbitOddNormalize.ratio nz (prim.ne_zero hp.out.ne_zero) den).symm)

#print axioms power

end
end Proofs.Beal.VariableOrbitOddAntisymmetric
