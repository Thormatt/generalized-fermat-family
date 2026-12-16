module

public import Proofs.Beal.VariableOrbitOddStrongLocal
import Mathlib.Tactic

/-! # A primitive divisor lies in the split progression -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddStrongSplit
open NumberField IsDedekindDomain VariableOrbitOddStrongLocal
noncomputable section
set_option maxHeartbeats 1100000

variable {p q : ℕ} [hp : Fact p.Prime] {a b : ℤ}

theorem below {r : ℕ} [hr : Fact r.Prime] {u : ZMod r} (hpo : Odd p)
    (cop : IsCoprime a b) (hu : IsPrimitiveRoot u p) (hit : (a:ZMod r)+b*u=0) :
    r%p=1 ∧ (r:ℤ)∣a^p+b^p ∧ ¬(r:ℤ)∣a+b := by
  have dv := hu.dvd_of_pow_eq_one _ (ZMod.pow_card_sub_one_eq_one (hu.ne_zero hp.out.ne_zero))
  refine ⟨?_,?_,?_⟩
  · conv_lhs => rw [←Nat.sub_add_cancel hr.out.one_lt.le]
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd dv,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hp.out.one_lt]
  · rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,Int.cast_pow,Int.cast_pow,
      eq_neg_of_add_eq_zero_left hit,hpo.neg_pow,mul_pow,hu.pow_eq_one,mul_one,neg_add_cancel]
  · intro dv
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr dv
    rw [Int.cast_add] at e
    have z : (b:ZMod r)*(u-1)=0 := by linear_combination hit-e
    have bz := (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr (hu.ne_one hp.out.one_lt))
    have h : IsCoprime (a:ZMod r) (b:ZMod r) := cop.map (Int.castRingHom (ZMod r))
    rw [bz,add_zero] at e
    rw [bz,e] at h
    exact (h.isUnit_of_dvd dvd_rfl).ne_zero rfl

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {z : K} (hz : IsPrimitiveRoot z p)

include hz in
theorem step (hpo : Odd p) (cop : IsCoprime a b) (good : Good p q a b)
    (P : HeightOneSpectrum (𝓞 K)) (away : (p:𝓞 K) ∉ P.asIdeal) :
    (q:ℤ) ∣ WithZero.log (P.valuation K ((a:K)+b*z)) := by
  by_cases hit : (a:𝓞 K)+b*hz.toInteger ∈ P.asIdeal
  · obtain ⟨r,hr,u,ι,hu,he⟩ := VariableOrbitJacobiSplit.root hz cop P away (Or.inl hit)
    obtain ⟨φ,gen⟩ := VariableOrbitJacobiResidue.evaluate hz hu
    have ker := VariableOrbitJacobiResidue.kernel hz P ι he φ gen
    have e := (ker _).mp hit
    rw [map_add,map_mul,map_intCast,map_intCast,gen] at e
    obtain ⟨cls,dv,skip⟩ := below hpo cop hu e
    obtain ⟨k,t,factored,unit⟩ := good r hr.out cls dv skip
    have tunit : (t:𝓞 K) ∉ P.asIdeal := by
      rw [ker,map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact unit
    have h := VariableOrbitOddStrongLocal.order hpo P away
      (x:=(a:𝓞 K)) (y:=(b:𝓞 K)) (z:=hz.toInteger) (r:=(r:𝓞 K)) (k:=k) (q:=q)
      (Subtype.ext hz.pow_eq_one) (cop.map (Int.castRingHom (𝓞 K)))
      (by exact_mod_cast factored) tunit
    rw [←P.valuation_of_algebraMap (K:=K)] at h
    simp only [map_add,map_mul,map_intCast] at h
    exact h
  · rw [VariableOrbitJacobiSupport.linear_unit hz P hit]
    simp

#print axioms below
#print axioms step

end
end Proofs.Beal.VariableOrbitOddStrongSplit
