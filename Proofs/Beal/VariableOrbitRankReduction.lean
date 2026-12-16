module

public import Proofs.Beal.VariableOrbitRankCases
public import Proofs.Beal.VariableOrbitRankShiftVisible
public import Proofs.Beal.VariableOrbitRankRationalExclude
import Mathlib.Tactic

/-! # The rank bound leaves only the infinity branch -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankReduction
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open NumberField VariableCover VariableAmbient VariableCusp
open VariableOrbitRankAudit (count)
open VariableOrbitRayAuxArtin (Laws)
open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitShiftPrimary (Tests)
open VariableSplitWitt (Shift)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [ho : Fact (Odd q)]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] [IsCMField B]
    {v : B} (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p)
    {K : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    (hw : IsPrimitiveRoot w p) (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
    {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    (laws : Laws) (big : 32<p) (large : 7≤q)
    {witness : ℕ → ℕ} (base : Certificate q (-1:(ZMod p)ˣ) witness)
    (degree : Odd (orderOf (q:ZMod p))) (size : 2*orderOf (q:ZMod p)=p-1)
    (slope : p<q → VariableAwaySlope.Sound p q)
    (rank : count E h ≤ q)
    (single : Shift h .axis ho.out hw)

include E hv hw ord gen laws big large base degree size slope rank single

theorem infinity (cp : q.Coprime (p-1)) (checks : Tests hv q)
    {a b c : ℤ} (nz : a*b*c≠0) (prim : Int.gcd (Int.gcd a b) c=1) (eq : a^p+b^p=c^q) :
    IsCoprime a b ∧ (q:ℤ)^2 ∣ a+b ∧ a+b≠0 ∧ VariableOrbitRankInfinityPower.Data p q a b v := by
  obtain ⟨ab,cases⟩ := VariableOrbitRankCases.branches h hv ho.out cp checks slope base nz prim eq
  refine ⟨ab,?_⟩
  rcases cases with ⟨db,k,x⟩ | ⟨da,k,x⟩ | ⟨depth,e,k,u,y,sum,factor⟩ | inf
  · exact (VariableOrbitRankShiftVisible.exclude E h hv hw ord gen laws big base degree size
      rank single ab db x).elim
  · exact (VariableOrbitRankShiftVisible.exclude E h hv hw ord gen laws big base degree size
      rank single ab.symm da x).elim
  · have cop : q.Coprime (orderOf (q:ZMod p)) := cp.of_dvd_right
      (size ▸ dvd_mul_left (orderOf (q:ZMod p)) 2)
    exact (VariableOrbitRankRationalExclude.exclude E h hv hw ord gen laws big large base
      degree size cop rank ab sum depth factor).elim
  exact inf

#print axioms infinity

end
end Proofs.Beal.VariableOrbitRankReduction
