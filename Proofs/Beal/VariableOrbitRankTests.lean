module

public import Proofs.Beal.VariableOrbitRankInfinityExclude
public import Proofs.Beal.VariableOrbitRankInfinityDual
public import Proofs.Beal.VariableOrbitRankJoint
public import Proofs.Beal.VariableOrbitRankArithmetic
import Mathlib.Tactic

/-! # Three branch exclusions from a base row, a real row and a torsion bound -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankTests
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField
open VariableOrbitRankArithmetic (Preliminary Tests)
open VariableOrbitRankAudit (count)
open VariableOrbitRankCriterion (numerator)
open VariableOrbitRayAuxArtin (Laws)
open VariableOrbitBernoulliFinite (row)
open VariableOrbitUniversalAlgebra (P)
open VariableMultiples (Excluded)
set_option maxHeartbeats 6800000
set_option maxRecDepth 9200
set_option synthInstance.maxHeartbeats 220000
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

variable (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] [IsCMField B]
    {v : B} (hv : IsPrimitiveRoot v p)
    {K : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    (hw : IsPrimitiveRoot w p) (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
    {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))

include E hv hw ord gen

theorem signed (laws : Laws) (a : Preliminary p q) (real : row p q (q-1) ∣ P p q)
    (rank : count E a.h ≤ q) : Excluded p q := by
  let _ : Fact (Odd q) := ⟨a.odd⟩
  obtain ⟨l,base⟩ := a.base
  obtain ⟨axis,vis⟩ := VariableOrbitRankInfinityDual.both a.h a.odd hw a.big a.degree a.size a.cop real
  have three : (3:K)≠0 := by
    rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff K q]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by have := a.large;omega)
  obtain ⟨o,ns⟩ := VariableOrbitRankInfinityChoice.choose w three
  intro A B' C nz prim
  refine VariableOrbitRankJoint.row E a.h hv hw ord gen laws a.big a.large base a.degree a.size
    a.slope rank axis a.cop real ?_ nz prim
  intro x y cop depth sn dat
  exact VariableOrbitRankInfinityExclude.exclude E a.h hv hw ord gen laws a.big base a.degree a.size
    rank ns (vis o) cop depth sn dat

theorem power (laws : Laws) (a : Preliminary p q) (real : row p q (q-1) ∣ P p q)
    (test : ¬ q^2 ∣ numerator E a.h) : Excluded p q := by
  let _ : Fact (Odd q) := ⟨a.odd⟩
  intro A B' C nz prim
  exact signed E hv hw ord gen laws a real (VariableOrbitRankCriterion.bound E a.h test) nz prim

#print axioms signed
#print axioms power

end
end Proofs.Beal.VariableOrbitRankTests
