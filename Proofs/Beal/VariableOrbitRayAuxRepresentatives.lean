module

public import Proofs.Beal.VariableOrbitRayAuxVirtual
public import Proofs.Beal.VariableDetection
import Mathlib.Tactic

/-! # Integral representatives of inverse classes at split places -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayAuxRepresentatives
open Finset NumberField VariableUnits VariableRealFactor
noncomputable section
set_option maxHeartbeats 800000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "Q" => ZMod q
local notation "P" => ZMod p
open VariableOrbitRayAuxResidue (point Y)
open VariableOrbitRayAuxSymbol (Log)
variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
local notation "M" => ZMod ℓ
variable {d : ZMod p → ZMod ℓ} {lg : ZMod ℓ → ZMod q}
    {family : (ZMod p → ZMod q) → Prop}

open VariableOrbitRayAuxLocal (Constant Realizes)
open VariableOrbitRayAuxVirtual (Colors Detect)
open VariableOrbitRayAuxDirect (Virtual Test)
open VariableExclusion (powerClass)
variable {K : Type*} [Field K] [NumberField K]
    {I : Type*} [Fintype I] {T : I → O K} {R : I → ZMod p → ZMod q}
    {u : O K} {e : I → ZMod q}

/-- Positive exponents for the inverse class let us take the qth root
of an integral element, including at split places where u vanishes. -/
def Rep (T : I → O K) (u : O K) (e : I → Q) : Prop :=
  ∃ y : F K, ((u * ∏ i, T i ^ (e i).val : O K) : F K) = y^q

omit [NumberField K] in
theorem of_classes {x : (F K)ˣ} {v : I → (F K)ˣ} (hu : (x : F K) = u)
    (hv : ∀ i, (v i : F K) = T i)
    (rep : powerClass q x * ∏ i, powerClass q (v i) ^ (e i).val = 1) :
    Rep T u e := by
  let a := x * ∏ i, (v i) ^ (e i).val
  have h : powerClass q a = 1 := by
    simpa only [a,map_mul,map_prod,map_pow] using rep
  obtain ⟨y,hy⟩ := (VariableDetection.trivial_iff q a).mp h
  refine ⟨y,?_⟩
  rw [←hy]
  change algebraMap (O K) (F K) _ = _
  simp only [a,map_mul,map_prod,map_pow,Units.val_mul,Units.coe_prod,Units.val_pow_eq_pow_val,
    hu,hv]

omit [NumberField K] in
theorem integral (rep : Rep T u e) :
    ∃ y : O K, u * ∏ i, T i ^ (e i).val = y^q := by
  obtain ⟨y,hy⟩ := rep
  have int : IsIntegral ℤ y := IsIntegral.of_pow hq.out.pos
    (hy ▸ (u * ∏ i, T i ^ (e i).val : O K).isIntegral_coe)
  let w : O K := ⟨y,int⟩
  exact ⟨w,RingOfIntegers.coe_injective (K := F K)
    (hy.trans (map_pow (algebraMap (O K) (F K)) w q).symm)⟩

omit [NumberField K] in
theorem recover (rep : Rep T u e) (he : e = 0) : ∃ y : O K, u = y^q := by
  simpa [he] using integral rep

/-- Additive symbol table for the element represented by an inverse word. -/
def values (R : I → P → Q) (e : I → Q) (a : P) : Q :=
  -(∑ i, e i * R i a)

variable {z : K} (hz : IsPrimitiveRoot z p)

/-- The simultaneous auxiliary reductions of each representative must
be nonzero. Each logarithm column may have its own constant offset. -/
def Tables (d : P → M) (lg : M → Q) (T : I → O K) (R : I → P → Q) : Prop :=
  ∃ c : I → Q, ∀ a : P, a ≠ 0 → ∃ φ : O K →+* M, φ (delta hz) = d a ∧
    ∀ i, φ (T i) ≠ 0 ∧ lg (φ (T i)) = R i a + c i

include hz

theorem realizes (log : Log lg) (tables : Tables hz d lg T R) (rep : Rep T u e) :
    Realizes hz d lg u (values R e) := by
  obtain ⟨c,ht⟩ := tables
  obtain ⟨y,hy⟩ := integral rep
  refine ⟨-(∑ i, e i * c i),fun a ha => ?_⟩
  obtain ⟨φ,hd,hr⟩ := ht a ha
  refine ⟨φ,hd,fun hu => ?_⟩
  have eq := congrArg φ hy
  simp only [map_mul,map_prod,map_pow] at eq
  have hn (i : I) := pow_ne_zero (e i).val (hr i).1
  have np := prod_ne_zero_iff.mpr fun i (_ : i ∈ univ) => hn i
  have ny : φ y ≠ 0 := by
    intro zero
    rw [zero,zero_pow hq.out.ne_zero] at eq
    exact mul_ne_zero hu np eq
  have h := congrArg lg eq
  rw [log _ _ hu np,VariableOrbitRayAuxSymbol.power log ny q,ZMod.natCast_self,
    zero_mul,VariableOrbitRayAuxSymbol.product log univ _ hn] at h
  have hrow (i : I) : lg (φ (T i) ^ (e i).val) = e i * R i a + e i * c i := by
    rw [VariableOrbitRayAuxSymbol.power log (hr i).1,ZMod.natCast_zmod_val,(hr i).2,mul_add]
  simp only [hrow,sum_add_distrib] at h
  rw [values,← neg_add]
  exact eq_neg_of_add_eq_zero_left h

#print axioms of_classes
#print axioms integral
#print axioms recover
#print axioms realizes

end
end Proofs.Beal.VariableOrbitRayAuxRepresentatives
