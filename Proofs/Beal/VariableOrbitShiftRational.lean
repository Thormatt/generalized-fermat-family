module

public import Proofs.Beal.VariableOrbitProjectComplete
public import Proofs.Beal.VariableOrbitRayDeepUnit
public import Proofs.Beal.VariableOrbitRayResidue
public import Proofs.Beal.VariableOrbitShiftPrimary
import Mathlib.Tactic

/-! # Every conjugate at a small embedding has the same rational power class -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftRational
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableWitt VariableAmbient VariableIntegral VariableRealFactor
open VariableOrbitRayResidue (integer integer_val)
variable {q : ℕ} [hq : Fact q.Prime] {r : ℤ}
set_option synthInstance.maxHeartbeats 180000

section
variable {R : Type*} [CommRing R] [IsAdicComplete (Ideal.span {(q:R)}) R]

theorem unit (nr : ¬(q:ℤ)∣r) : IsUnit (r:R) := by
  have co : IsCoprime (q:ℤ) r := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,hq.out.coprime_iff_not_dvd]
    exact fun d => nr (Int.natAbs_dvd_natAbs.mp (by simpa using d))
  have eq : IsCoprime (q:R) (r:R) := by
    simpa using co.map (Int.castRingHom R)
  obtain ⟨a,b,e⟩ := eq
  apply isUnit_of_mul_isUnit_left (y:=b)
  apply Ideal.isUnit_of_sub_one_mem_jacobson
  apply IsAdicComplete.le_jacobson (Ideal.span {(q:R)})
  rw [Ideal.mem_span_singleton]
  exact ⟨-a,by linear_combination e⟩

theorem congruent (odd : Odd q) (nr : ¬(q:ℤ)∣r) {u : R} (cong : (q:R)^2 ∣ u-(r:R)) :
    ∃ v : R, u=(r:R)*v^q := by
  obtain ⟨a,ha⟩ := cong
  obtain ⟨t,ht⟩ := isUnit_iff_exists_inv.mp (unit (R:=R) nr)
  obtain ⟨x,hx⟩ := VariableOrbitRayDeepUnit.power odd (a*t)
  refine ⟨1+q*x,?_⟩
  rw [hx]
  linear_combination ha - ((q:R)^2*a)*ht
end

variable {K : Type*} [Field K] [Finite K] [CharP K q]

theorem complete (q : ℕ) [Fact q.Prime] (K : Type*) [Field K] [Finite K] [CharP K q] :
    IsAdicComplete (Ideal.span {(q:order q K)}) (order q K) := by
  let _ : Module.Finite (W q K) (order q K) := Module.Finite.of_basis (integralBasis q K).basis
  have h := VariableOrbitProjectComplete.finite_module (Ideal.span {(q:W q K)}) (order q K)
  have hm := (IsAdicComplete.map_algebraMap_iff (S:=order q K) _ _).mpr h
  rw [Ideal.map_span,Set.image_singleton,map_natCast] at hm
  exact hm

variable {B : Type*} [Field B]

theorem representative (f : B →+* T q K) (odd : Odd q)
    {u : O B} (nr : ¬(q:ℤ)∣r) (cong : (q:O B)^2 ∣ u-(r:O B)) :
    ∃ v : T q K, f (algebraMap (O B) B u)=(r:T q K)*v^q := by
  let _ := complete q K
  let i := f.comp (algebraMap (F B) B)
  have hit := map_dvd (integer i) cong
  rw [map_pow,map_natCast,map_sub,map_intCast] at hit
  obtain ⟨v,hv⟩ := congruent odd nr hit
  have e := congrArg (order q K).val hv
  rw [map_mul,map_intCast,map_pow] at e
  refine ⟨(v:T q K),?_⟩
  rw [IsScalarTower.algebraMap_apply (O B) (F B) B]
  exact e

#print axioms unit
#print axioms congruent
#print axioms complete
#print axioms representative

end
end Proofs.Beal.VariableOrbitShiftRational
