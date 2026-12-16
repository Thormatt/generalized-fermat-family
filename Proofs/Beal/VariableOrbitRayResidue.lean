module

public import Proofs.Beal.VariableIntegral
public import Proofs.Beal.VariableOrbitWittInclude
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.Tactic

/-! # Reduction of algebraic integers through a Witt embedding -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayResidue
open NumberField IsDedekindDomain VariableAmbient VariableWitt VariableIntegral
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {q : ℕ} [hq : Fact q.Prime]
    {M : Type*} [Field M] [Finite M] [CharP M q]
    {E : Type*} [Field E]

open PowerSeries in
def constant (q : ℕ) [h : Fact q.Prime] (M : Type*) [Field M] :
    VariableLocalMatrix.Truncated q M →+* M :=
  Ideal.Quotient.lift _ constantCoeff (fun _ hx =>
    X_dvd_iff.mp ((dvd_pow_self _ (by have := h.out.one_lt; omega : q-1 ≠ 0)).trans
      (Ideal.mem_span_singleton.mp hx)))

def residue (q : ℕ) [Fact q.Prime] (M : Type*) [Field M] [Finite M] [CharP M q] :
    order q M →+* M :=
  (constant q M).comp (reduce q M)

theorem residue_pi :
    residue q M (uniformizer q M) = 0 := by
  rw [residue,RingHom.comp_apply,reduce_uniformizer]
  exact PowerSeries.constantCoeff_X

theorem residue_base (a : W q M) :
    residue q M (algebraMap (W q M) (order q M) a) = ρ q M a := by
  change constant q M (reduceHom q M (algebraMap (W q M) (order q M) a)) = _
  rw [AlgHom.commutes]
  exact PowerSeries.constantCoeff_C _

variable (g : E →+* T q M)

def integer : 𝓞 E →+* order q M :=
  (g.comp (algebraMap (𝓞 E) E)).codRestrict (order q M) fun x =>
    integral_in_order q M (IsIntegral.map_of_comp_eq
      (Int.castRingHom (W q M)) g (RingHom.ext_int _ _) x.property)

theorem integer_val (x : 𝓞 E) : (integer g x : T q M) = g (x:E) := rfl

def red : 𝓞 E →+* M := (residue q M).comp (integer g)

theorem red_xi (x : 𝓞 E) (h : g (x:E) = ξ q M) : red g x = 1 := by
  have eq : integer g x = xiOrder q M :=
    Subtype.ext (h.trans (xi_val q M).symm)
  rw [red,RingHom.comp_apply,eq,xiOrder,(residue q M).map_add,residue_pi,(residue q M).map_one,zero_add]

theorem red_z (x : 𝓞 E) (w : M) (h : g (x:E) = Z q w) : red g x = w := by
  have eq : integer g x = zOrder q w := Subtype.ext h
  rw [red,RingHom.comp_apply,eq,zOrder,residue_base,residue_liftRoot]

theorem red_q : red g (q:𝓞 E) = 0 := by rw [map_natCast,CharP.cast_eq_zero M q]

variable [NumberField E]

def prime : HeightOneSpectrum (𝓞 E) :=
  ⟨RingHom.ker (red g), RingHom.ker_isPrime _, by
    intro h
    have mem : (q:𝓞 E) ∈ RingHom.ker (red g) := red_q g
    rw [h,Ideal.mem_bot] at mem
    exact Nat.cast_ne_zero.mpr hq.out.ne_zero mem⟩

theorem mem (x : 𝓞 E) : x ∈ (prime g).asIdeal ↔ red g x = 0 := Iff.rfl

theorem mem_q : (q:𝓞 E) ∈ (prime g).asIdeal := red_q g

open Polynomial in
theorem constant_term (y : order q M) :
    ∃ c : W q M, ∃ b : order q M,
      y = algebraMap (W q M) (order q M) c + uniformizer q M * b := by
  obtain ⟨P,hP⟩ := (integralBasis q M).exists_eq_aeval' y
  have gen : (integralBasis q M).gen = uniformizer q M := Algebra.adjoin.powerBasis'_gen _
  rw [gen] at hP
  have d : uniformizer q M ∣ y - algebraMap (W q M) (order q M) (P.coeff 0) := by
    rw [hP,coeff_zero_eq_aeval_zero',←eval_map_algebraMap,←eval_map_algebraMap]
    simpa only [sub_zero] using sub_dvd_eval_sub (uniformizer q M) 0
      (P.map (algebraMap (W q M) (order q M)))
  obtain ⟨b,hb⟩ := d
  exact ⟨P.coeff 0,b,(sub_eq_iff_eq_add'.mp hb)⟩

#print axioms mem
#print axioms red_xi
#print axioms red_z
#print axioms constant_term

end
end Proofs.Beal.VariableOrbitRayResidue
