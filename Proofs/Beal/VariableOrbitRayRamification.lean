module

public import Proofs.Beal.VariableOrbitRayCard
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
public import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.Tactic

/-! # First order of the cyclotomic parameter under Witt embeddings -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayRamification
open NumberField IsDedekindDomain VariableAmbient VariableWitt VariableIntegral
open VariableOrbitRayResidue
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {q : ℕ} [hq : Fact q.Prime]
    {M : Type*} [Field M] [Finite M] [CharP M q]
    {E : Type*} [Field E] [NumberField E]
set_option synthInstance.maxHeartbeats 150000

private theorem pi_ne : uniformizer q M ≠ 0 := by
  intro eq
  have zero : ξ q M - 1 = 0 := congrArg (fun y : order q M => (y:T q M)) eq
  exact (ξ_primitive q M).ne_one hq.out.one_lt (sub_eq_zero.mp zero)

open Polynomial in
private theorem pi_dvd_q : uniformizer q M ∣ (q:order q M) := by
  have root : IsPrimitiveRoot (xiOrder q M) q := by
    apply IsPrimitiveRoot.of_map_of_injective (f:=(order q M).val) _ Subtype.val_injective
    change IsPrimitiveRoot (xiOrder q M : T q M) q
    rw [xi_val]
    exact ξ_primitive q M
  have eq : eval (xiOrder q M) (cyclotomic q (order q M)) = 0 :=
    root.isRoot_cyclotomic hq.out.pos
  have h := sub_dvd_eval_sub (xiOrder q M) 1 (cyclotomic q (order q M))
  rw [eq,eval_one_cyclotomic_prime,zero_sub,dvd_neg,xiOrder,add_sub_cancel_right] at h
  exact h

theorem pi_dvd {y : order q M} (h : residue q M y = 0) :
    uniformizer q M ∣ y := by
  obtain ⟨c,b,rfl⟩ := constant_term y
  rw [(residue q M).map_add,(residue q M).map_mul,residue_pi,zero_mul,add_zero,residue_base] at h
  have hd := map_dvd (algebraMap (W q M) (order q M)) ((kernel q M c).mp h)
  rw [map_natCast] at hd
  exact dvd_add (pi_dvd_q.trans hd) (dvd_mul_right ..)

omit hq [Finite M] [CharP M q] in
private theorem square_impossible {R : Type*} [CommRing R] [IsDomain R] (r : R →+* M)
    {u : R} (nu : u ≠ 0) (hu : r u = 0) (d : u*u ∣ u) : False := by
  have unit := isUnit_of_dvd_one ((mul_dvd_mul_iff_left nu).mp
    (show u*u ∣ u*1 by rw [mul_one]; exact d))
  have bad := unit.map r
  rw [hu] at bad
  exact not_isUnit_zero bad

variable (g : E →+* T q M) (x : 𝓞 E) (h : g (x:E) = ξ q M)

include h in
theorem parameter : x-1 ∈ (prime g).asIdeal ∧ x-1 ∉ (prime g).asIdeal ^ 2 := by
  refine ⟨?_,fun bad => ?_⟩
  · rw [mem,map_sub,red_xi g x h,map_one,sub_self]
  have le : (prime g).asIdeal.map (integer g) ≤ Ideal.span {uniformizer q M} := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    exact Ideal.mem_span_singleton.mpr (pi_dvd ((mem g a).mp ha))
  have ht := Ideal.mem_map_of_mem (integer g) bad
  rw [Ideal.map_pow] at ht
  have em := Ideal.pow_right_mono le 2 ht
  have eq : integer g (x-1) = uniformizer q M := by
    apply Subtype.ext
    rw [integer_val,RingOfIntegers.coe_eq_algebraMap,map_sub,map_one,map_sub,map_one]
    exact congrArg (fun u => u - 1) h
  rw [eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton,sq] at em
  exact square_impossible (residue q M) pi_ne residue_pi em

include h in
theorem first : (prime g).intValuation (x-1) = WithZero.exp (-1:ℤ) := by
  obtain ⟨one,two⟩ := parameter g x h
  have nz : x-1 ≠ 0 := fun zero => two (zero.symm ▸ Ideal.zero_mem _)
  have lt := ((prime g).intValuation_lt_one_iff_mem _).mpr one
  rw [← (prime g).intValuation_le_pow_iff_mem,
    (prime g).intValuation_eq_exp_neg_multiplicity nz,WithZero.exp_le_exp] at two
  rw [(prime g).intValuation_eq_exp_neg_multiplicity nz,← WithZero.exp_zero,WithZero.exp_lt_exp] at lt
  rw [(prime g).intValuation_eq_exp_neg_multiplicity nz,WithZero.exp_inj]
  omega

section
variable {L : Type*} [Field L] [NumberField L] [Algebra E L]
    (a : E →+* T q (ZMod q)) (f : L →+* T q M) (i : ZMod q →+* M)
    (comm : ∀ u, f (algebraMap E L u) = VariableOrbitWittInclude.ext q i (a u))
    {y : 𝓞 E} (hy : a (y:E) = ξ q (ZMod q))

include comm hy in
theorem index : (prime f).asIdeal.ramificationIdx (𝓞 E) = 1 := by
  let _ := VariableOrbitRayCard.over_prime a f i comm
  have hz : f (algebraMap (𝓞 E) (𝓞 L) y : L) = ξ q M := by
    change f (algebraMap E L (y:E)) = _
    rw [comm,hy,VariableOrbitWittInclude.root]
  have e := HeightOneSpectrum.intValuation_liesOver (prime a) (prime f) (y-1)
  rw [map_sub (algebraMap (𝓞 E) (𝓞 L)),map_one (algebraMap (𝓞 E) (𝓞 L)),
    first a y hy,first f _ hz,←WithZero.exp_nsmul,WithZero.exp_inj,
    nsmul_eq_mul,mul_neg_one] at e
  omega
end

#print axioms parameter
#print axioms first
#print axioms index

end
end Proofs.Beal.VariableOrbitRayRamification
