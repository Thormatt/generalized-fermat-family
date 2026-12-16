module

public import Proofs.Beal.VariableOrbitRoomEightAxis
public import Proofs.Beal.VariableOrbitRoomEightDiagonal
public import Proofs.Beal.VariableOrbitRankTests
import Mathlib.Tactic

/-! # Combining the signed branches under a common capacity bound -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomFourthJoint
noncomputable section

open NumberField
open VariableOrbitRankArithmetic (Preliminary)
open VariableOrbitRoomCapacity (Limit)
open VariableOrbitRayAuxArtin (Laws)
open VariableOrbitBernoulliFinite (row)
open VariableOrbitUniversalAlgebra (P)
open VariableMultiples (Excluded)
set_option maxHeartbeats 6800000
set_option maxRecDepth 9200
set_option synthInstance.maxHeartbeats 220000
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

/-- The remaining infinity-branch input with the common capacity bound. -/
def End (p q : ℕ) [Fact p.Prime] [Fact q.Prime] : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] [IsCMField B]
    {v : B} (_hv : IsPrimitiveRoot v p)
    {K : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    (_hw : IsPrimitiveRoot w p) (_ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
    {g : ℕ} (_gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    (a : Preliminary p q) (_real : row p q (q-1) ∣ P p q) (_limit : Limit E a.h) {x y : ℤ},
    IsCoprime x y → (q:ℤ)^2 ∣ x+y → x+y ≠ 0 →
      VariableOrbitRankInfinityPower.Data p q x y v → False

variable (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] [IsCMField B]
    {v : B} (hv : IsPrimitiveRoot v p)
    {K : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    (hw : IsPrimitiveRoot w p) (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
    {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))

include E hv hw ord gen

theorem signed (finish : End p q) (laws : Laws) (a : Preliminary p q) (real : row p q (q-1) ∣ P p q)
    (limit : Limit E a.h) : Excluded p q := by
  let _ : Fact (Odd q) := ⟨a.odd⟩
  obtain ⟨l,base⟩ := a.base
  obtain ⟨axis,_⟩ := VariableOrbitRankInfinityDual.both a.h a.odd hw a.big a.degree a.size a.cop real
  have cp : q.Coprime (p-1) := by
    refine hq.out.coprime_iff_not_dvd.mpr fun dv => a.cop ?_
    have z := (ZMod.natCast_eq_zero_iff (p-1) q).mpr dv
    rw [Nat.cast_sub hp.out.one_le,Nat.cast_one,sub_eq_zero] at z
    exact z
  have primary := VariableOrbitShiftPrimaryLaw.primary (B:=B) laws a.h
    (by have := a.large;omega) a.cop real
  have all := VariableOrbitRankShiftVisible.visible a.h hw a.degree a.size axis
  intro x y z nz prim eq
  obtain ⟨ab,cases⟩ := VariableOrbitRankCases.branches a.h hv a.odd cp
    (primary.tests hv) a.slope base nz prim eq
  rcases cases with ⟨db,k,vb⟩ | ⟨da,k,va⟩ | ⟨depth,e,k,u,t,sum,fac⟩ | ⟨depth,sn,dat⟩
  · exact VariableOrbitRoomEightAxis.exclude E a.h hv hw ord gen limit a.big base
      a.degree a.size all ab db vb
  · exact VariableOrbitRoomEightAxis.exclude E a.h hv hw ord gen limit a.big base
      a.degree a.size all ab.symm da va
  · have cop : q.Coprime (orderOf (q:ZMod p)) := cp.of_dvd_right
      (a.size ▸ dvd_mul_left (orderOf (q:ZMod p)) 2)
    exact VariableOrbitRoomEightDiagonal.exclude E a.h hv hw ord gen limit a.big a.large base
      a.degree a.size cop ab sum depth fac
  · exact finish E hv hw ord gen a real limit ab depth sn dat

#print axioms signed

end
end Proofs.Beal.VariableOrbitRoomFourthJoint
