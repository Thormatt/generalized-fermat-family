module

public import Proofs.Beal.VariableOrbitRankReduction
public import Proofs.Beal.VariableOrbitRankDepth
public import Proofs.Beal.VariableOrbitShiftPrimaryLaw
public import Proofs.Beal.VariableMultiples
import Mathlib.Tactic

/-! # Joint signed exclusion conditional on the remaining infinity obstruction -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankJoint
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
    {B : Type} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] [IsCMField B]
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

open VariableMultiples (Excluded)

theorem exclude (cp : q.Coprime (p-1)) (checks : Tests hv q)
    (inf : ∀ {a b : ℤ}, IsCoprime a b → (q:ℤ)^2 ∣ a+b → a+b≠0 →
      VariableOrbitRankInfinityPower.Data p q a b v → False) : Excluded p q := by
  intro a b c nz prim eq
  obtain ⟨ab,depth,sn,data⟩ := VariableOrbitRankReduction.infinity E h hv hw ord gen laws
    big large base degree size slope rank single cp checks nz prim eq
  exact inf ab depth sn data

theorem row (cop : (p:ZMod q)≠1)
    (dvd : VariableOrbitBernoulliFinite.row p q (q-1) ∣ VariableOrbitUniversalAlgebra.P p q)
    (inf : ∀ {a b : ℤ}, IsCoprime a b → (q:ℤ)^2 ∣ a+b → a+b≠0 →
      VariableOrbitRankInfinityPower.Data p q a b v → False) : Excluded p q := by
  have cp : q.Coprime (p-1) := by
    refine hq.out.coprime_iff_not_dvd.mpr fun dv => cop ?_
    have z := (ZMod.natCast_eq_zero_iff (p-1) q).mpr dv
    rw [Nat.cast_sub hp.out.one_le,Nat.cast_one,sub_eq_zero] at z
    exact z
  have primary := VariableOrbitShiftPrimaryLaw.primary (B:=B) laws h (by omega) cop dvd
  intro a b c nz prim
  exact exclude E h hv hw ord gen laws big large base degree size slope rank single cp
    (primary.tests hv) inf nz prim

#print axioms exclude
#print axioms row

end
end Proofs.Beal.VariableOrbitRankJoint
