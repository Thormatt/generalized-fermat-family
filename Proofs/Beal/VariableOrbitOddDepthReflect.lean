module

public import Proofs.Beal.VariableAwayFrobenius
public import Proofs.Beal.VariableOrbitRaySlopeCharacter
import Mathlib.Tactic

/-! # Reflecting q-power congruences at a distinct cyclotomic conductor -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDepthReflect
open Finset Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

open NumberField
open VariableAwayFrobenius (sigma sigma_gen frobenius_mod)
open VariableOrbitRaySlopeCharacter (aut root)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {z : K} (hz : IsPrimitiveRoot z p)

include hz

theorem step (ne : p ≠ q) {x y : 𝓞 K} (h : (q:𝓞 K) ∣ x^q-y^q) :
    (q:𝓞 K) ∣ x-y := by
  let u := ZMod.unitOfCoprime q ((Nat.coprime_primes hq.out hp.out).mpr ne.symm)
  let σ := RingOfIntegers.mapRingEquiv (aut K u)
  have head : σ hz.toInteger = hz.toInteger ^ q := by
    apply Subtype.ext
    change aut K u z = z ^ q
    rw [root hz]
    unfold u
    rw [ZMod.coe_unitOfCoprime,ZMod.val_natCast,hz.eq_orderOf,pow_mod_orderOf]
  have eq : (sigma hz ne.symm).toRingHom = σ.toRingHom := by
    apply congrArg AlgHom.toRingHom (hz.integralPowerBasis.algHom_ext
      (f:=sigma hz ne.symm) (g:=σ.toRingHom.toIntAlgHom) ?_)
    rw [hz.integralPowerBasis_gen,sigma_gen]
    exact head.symm
  have back (v : 𝓞 K) : (q:𝓞 K) ∣ v^q - σ v := by
    rw [←show sigma hz ne.symm v = σ v from DFunLike.congr_fun eq v]
    exact frobenius_mod hz ne.symm v
  have a : (q:𝓞 K) ∣ σ x - σ y := by
    rw [show σ x - σ y = (x^q-y^q) - (x^q - σ x) + (y^q - σ y) by ring]
    exact dvd_add (dvd_sub h (back x)) (back y)
  simpa only [map_natCast,map_sub,RingEquiv.symm_apply_apply] using map_dvd σ.symm a

theorem reflect (ne : p ≠ q) (m : ℕ) {x y : 𝓞 K}
    (h : (q:𝓞 K) ∣ x^(q^m)-y^(q^m)) : (q:𝓞 K) ∣ x-y := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [pow_succ,pow_mul,pow_mul y] at h
    exact ih (step hz ne h)

#print axioms step
#print axioms reflect

end
end Proofs.Beal.VariableOrbitOddDepthReflect
