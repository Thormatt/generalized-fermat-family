module

public import Proofs.Beal.VariableOrbitRankShiftRank
public import Proofs.Beal.VariableOrbitRankCriterion
import Mathlib.Tactic

/-! # The rank-one obstruction for the shifted axis -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankShiftExclude
noncomputable section
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 9400

open NumberField VariableCover VariableAmbient VariableCusp
open VariableOrbitRankAudit (count)
open VariableOrbitRayAuxArtin (Laws)
open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitRayOrbitSum (primitive)
open VariableSplitWitt (Shift)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [ho : Fact (Odd q)]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] [IsCMField B]
    {v : B} (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p)
    {K : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    (hw : IsPrimitiveRoot w p) (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
    {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    (laws : Laws) (big : 32<p)
    {witness : ℕ → ℕ} (base : Certificate q (-1:(ZMod p)ˣ) witness)
    (degree : Odd (orderOf (q:ZMod p))) (size : 2*orderOf (q:ZMod p)=p-1)

include E ho hv hw ord gen laws big base degree size

theorem exclude (rank : count E h ≤ q)
    (vis : ∀ u : (ZMod p)ˣ, Shift h .axis ho.out (primitive hw u.ne_zero))
    {a b : ℤ} {k : ℕ} (ab : IsCoprime a b) (depth : (q:ℤ)^2 ∣ b)
    (axis : VariableOrbitProjectAxisLinear.Data p q k a b v) : False :=
  rank.not_gt (VariableOrbitRankShiftRank.forced E h hv hw ord gen laws big base degree size
    vis ab depth axis)

theorem numerator (test : ¬ q^2 ∣ VariableOrbitRankCriterion.numerator E h)
    (vis : ∀ u : (ZMod p)ˣ, Shift h .axis ho.out (primitive hw u.ne_zero))
    {a b : ℤ} {k : ℕ} (ab : IsCoprime a b) (depth : (q:ℤ)^2 ∣ b)
    (axis : VariableOrbitProjectAxisLinear.Data p q k a b v) : False :=
  exclude E h hv hw ord gen laws big base degree size
    (VariableOrbitRankCriterion.bound E h test) vis ab depth axis

#print axioms exclude
#print axioms numerator

end
end Proofs.Beal.VariableOrbitRankShiftExclude
