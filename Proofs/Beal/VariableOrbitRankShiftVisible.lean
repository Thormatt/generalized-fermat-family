module

public import Proofs.Beal.VariableOrbitRankShiftExclude
public import Proofs.Beal.VariableOrbitRayShiftDual
import Mathlib.Tactic

/-! # One visibility check for the shifted axis -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankShiftVisible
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

omit [Algebra (ZMod q) K] in
theorem visible (degree : Odd (orderOf (q:ZMod p))) (size : 2*orderOf (q:ZMod p)=p-1)
    (single : Shift h .axis ho.out hw) :
    ∀ u : (ZMod p)ˣ, Shift h .axis ho.out (primitive hw u.ne_zero) := by
  have full := VariableOrbitRayShiftDual.full (p:=p) (q:=q) (by
    rw [Nat.Coprime.orderOf_pow (Nat.coprime_two_right.mpr degree), size])
  exact fun _ => VariableOrbitRayShiftOrbit.visible h ho.out hw .axis full single _

include E ho hv hw ord gen laws big base degree size

theorem exclude (rank : count E h ≤ q)
    (single : Shift h .axis ho.out hw)
    {a b : ℤ} {k : ℕ} (ab : IsCoprime a b) (depth : (q:ℤ)^2 ∣ b)
    (axis : VariableOrbitProjectAxisLinear.Data p q k a b v) : False :=
  VariableOrbitRankShiftExclude.exclude E h hv hw ord gen laws big base degree size rank
    (visible h hw degree size single) ab depth axis

theorem numerator (test : ¬ q^2 ∣ VariableOrbitRankCriterion.numerator E h)
    (single : Shift h .axis ho.out hw)
    {a b : ℤ} {k : ℕ} (ab : IsCoprime a b) (depth : (q:ℤ)^2 ∣ b)
    (axis : VariableOrbitProjectAxisLinear.Data p q k a b v) : False :=
  VariableOrbitRankShiftExclude.numerator E h hv hw ord gen laws big base degree size test
    (visible h hw degree size single) ab depth axis

#print axioms visible
#print axioms exclude
#print axioms numerator

end
end Proofs.Beal.VariableOrbitRankShiftVisible
