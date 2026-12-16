module

public import Proofs.Beal.VariableOrbitCompositeMixedDivisor
public import Proofs.Beal.VariableOrbitClassGenerate
public import Proofs.Beal.VariableOrbitCompositeNorm
import Proofs.Beal.ExceptionalUnramifiedCharacter
import Mathlib.Tactic

/-! # Testing a product of Galois actions on prime ideals of prime norm -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCompositeFull
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset NumberField VariableClassAction
open VariableOrbitRaySlopeCharacter (aut)
open VariableOrbitCompositeMixed (lower)
open scoped nonZeroDivisors
variable {N : ℕ} [NeZero N]
local notation "U" => (ZMod N)ˣ
section
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]

def product (S : Finset U) : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K) where
  toFun c := ∏ i ∈ S, action K (aut K i⁻¹) c
  map_one' := by simp
  map_mul' := by intro x y; simp only [map_mul,prod_mul_distrib]

theorem criterion (S : Finset U) (I : (Ideal (𝓞 K))⁰) :
    product K S (ClassGroup.mk0 I)=1 ↔
      (∏ i ∈ S, I.val.map (RingOfIntegers.mapRingEquiv (aut K i⁻¹)).toRingHom).IsPrincipal := by
  let σ (i : (ZMod N)ˣ) := RingOfIntegers.mapRingEquiv (aut K i⁻¹)
  let J (i : (ZMod N)ˣ) : (Ideal (𝓞 K))⁰ :=
    ⟨I.val.map (σ i).toRingHom, mem_nonZeroDivisors_of_ne_zero (by
      intro h
      exact nonZeroDivisors.ne_zero I.prop
        ((Ideal.map_eq_bot_iff_of_injective (σ i).injective).mp h))⟩
  have eq : product K S (ClassGroup.mk0 I) = ClassGroup.mk0 (∏ i ∈ S, J i) := by
    rw [map_prod]
    change (∏ i ∈ S, action K (aut K i⁻¹) (ClassGroup.mk0 I)) = _
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ExceptionalUnramifiedCharacter.action_eq,ClassGroup.mulEquiv_mk0]
    rfl
  rw [eq,ClassGroup.mk0_eq_one_iff (∏ i ∈ S, J i).property,Submonoid.coe_finsetProd]


end

open IsDedekindDomain VariableOrbitClassCount VariableOrbitClassGenerate

/-- Every prime of prime norm at most N can be omitted. -/
theorem test {K G : Type*} [Field K] [NumberField K] [Group G]
    (φ : ClassGroup (𝓞 K) →* G)
    (h : ∀ P : HeightOneSpectrum (𝓞 K),
      (Ideal.absNorm P.asIdeal).Prime ∧ ¬ Ideal.absNorm P.asIdeal ∣ N →
      φ (ClassGroup.mk0 (prime P))=1) (C : ClassGroup (𝓞 K)) : φ C=1 := by
  have le : Subgroup.closure (generators (K:=K)
      {P | ¬ ((Ideal.absNorm P.asIdeal).Prime ∧ Ideal.absNorm P.asIdeal ∉ range (N+1))}) ≤ φ.ker := by
    rw [Subgroup.closure_le]
    rintro x ⟨P,out,rfl⟩
    have avail : (Ideal.absNorm P.asIdeal).Prime ∧ Ideal.absNorm P.asIdeal ∉ range (N+1) :=
      of_not_not out
    exact h P ⟨avail.1,fun dv => avail.2
      (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (NeZero.pos N) dv)))⟩
  rw [degree_one] at le
  exact le (Subgroup.mem_top C)

#print axioms criterion
#print axioms test
end
end Proofs.Beal.VariableOrbitCompositeFull
