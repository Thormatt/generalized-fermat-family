module

public import Proofs.Beal.VariableOrbitPairFields
public import Proofs.Beal.VariableSplitSymbolInertia
import Mathlib.Tactic

/-! # Valuation vectors on the primes over the exponent

A cyclic difference supported over p gives constant valuation digits
in each relative Galois orbit away from p. At q the tame lift preserves
each such orbit because its restriction fixes the p-th roots. A
nontrivial tame multiplier therefore forces the digit to vanish.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitUnitVector
open NumberField IsDedekindDomain VariableCover VariableOrbitSymbolAction
open VariableOrbitPairFields (supported preserve)
open VariableOrbitSevenVirtual (Away transfer)
open VariableSplitSymbolInertia (pullback motion)
open VariableExclusion (powerClass)
open scoped Pointwise
noncomputable section
set_option maxHeartbeats 1050000

variable {p q : ℕ} {L : Type*} [Field L] [NumberField L]

theorem digit {x y : Lˣ} [NeZero q] (v : HeightOneSpectrum (𝓞 L))
    (hp : (p:𝓞 L) ∉ v.asIdeal)
    (hy : powerClass q x / powerClass q y ∈ supported p q L) :
    (q:ℤ) ∣ WithZero.log (v.valuation L (x:L)) - WithZero.log (v.valuation L (y:L)) := by
  obtain ⟨u,e,hu⟩ := hy
  rw [←_root_.map_div (powerClass q) x y] at e
  have h := transfer e.symm v (hu v hp)
  rw [Units.val_div_eq_div_val,map_div₀,WithZero.log_div
    ((v.valuation L).ne_zero_iff.mpr x.ne_zero) ((v.valuation L).ne_zero_iff.mpr y.ne_zero)] at h
  exact h

variable {E : Type*} [Field E] [Algebra E L] {τ : Gal(L/E)}

theorem iterate {x : PowerClasses q L} (hd : act q τ.toRingEquiv x / x ∈ supported p q L)
    (n : ℕ) : act q (τ^n).toRingEquiv x / x ∈ supported p q L := by
  induction n with
  | zero =>
    rw [pow_zero]
    obtain ⟨w,rfl⟩ := VariableOrbitInflation.onto x
    change powerClass q w / powerClass q w ∈ _
    rw [div_self']
    exact (supported p q L).one_mem
  | succ n ih =>
    have h := (supported p q L).mul_mem (preserve τ.toRingEquiv _ ih) hd
    rw [map_div,div_mul_div_cancel] at h
    rw [pow_succ' τ]
    obtain ⟨w,rfl⟩ := VariableOrbitInflation.onto x
    exact h

variable [NumberField E] [Fact p.Prime] [hq : Fact q.Prime]
    [IsCyclotomicExtension {p*q} ℚ E]
    {z : E} (hz : IsPrimitiveRoot z p) {σ : E ≃+* E} (fix : σ z=z)
    {S : L ≃+* L} (lift : ∀ x, S (algebraMap E L x) = algebraMap E L (σ x))

include hz fix lift

theorem under (v : HeightOneSpectrum (𝓞 L)) (hv : (q:𝓞 L) ∈ v.asIdeal) :
    ∃ u : HeightOneSpectrum (𝓞 L), u.asIdeal.under (𝓞 E)=v.asIdeal.under (𝓞 E) ∧
      ∀ x : L, v.valuation L (S x)=u.valuation L x := by
  obtain ⟨u,hm,he⟩ := pullback S v
  refine ⟨u,?_,he⟩
  let Q := v.asIdeal.under (𝓞 E)
  have hQ : (q:𝓞 E) ∈ Q := by rw [Ideal.mem_under,map_natCast]; exact hv
  let w : HeightOneSpectrum (𝓞 E) :=
    ⟨Q,inferInstance,fun e => (Nat.cast_ne_zero.mpr hq.out.ne_zero : (q:𝓞 E) ≠ 0)
      (Ideal.mem_bot.mp (e ▸ hQ))⟩
  have : IsCyclotomicExtension {q*p} ℚ E := by rw [mul_comm]; infer_instance
  have eq := VariableExceptional.exceptional_ideal σ hz fix w hQ
  have ext (x : 𝓞 E) : RingOfIntegers.mapRingEquiv S (algebraMap (𝓞 E) (𝓞 L) x) =
      algebraMap (𝓞 E) (𝓞 L) (RingOfIntegers.mapRingEquiv σ x) :=
    RingOfIntegers.ext (lift (x:E))
  ext x
  rw [Ideal.mem_under,hm,ext,←Ideal.mem_under]
  change RingOfIntegers.mapRingEquiv σ x ∈ w.asIdeal ↔ x ∈ w.asIdeal
  simpa only [eq] using Ideal.apply_mem_of_equiv_iff (I:=w.asIdeal)
    (f:=RingOfIntegers.mapRingEquiv σ) (x:=x)

variable [IsGalois E L] (gen : ∀ g, g ∈ Subgroup.zpowers τ)
include gen

theorem value {x : Lˣ} {b : ℕ} (hb : (b:ZMod q) ≠ 1)
    (wt : act q S (powerClass q x) = powerClass q x ^ b)
    (hd : act q τ.toRingEquiv (powerClass q x) / powerClass q x ∈ supported p q L)
    (v : HeightOneSpectrum (𝓞 L)) (hp : (p:𝓞 L) ∉ v.asIdeal) (hv : (q:𝓞 L) ∈ v.asIdeal) :
    (q:ℤ) ∣ WithZero.log (v.valuation L (x:L)) := by
  have : IsGaloisGroup Gal(L/E) (𝓞 E) (𝓞 L) := IsGaloisGroup.of_isFractionRing _ _ _ E L
  obtain ⟨u,hu,he⟩ := under hz fix lift v hv
  obtain ⟨ρ,hρ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 E) (𝓞 L) Gal(L/E)
    u.asIdeal v.asIdeal hu
  obtain ⟨n,rfl : τ^n=ρ⟩ := mem_powers_iff_mem_zpowers.mpr (gen ρ)
  have a := iterate hd n
  rw [component] at a
  have ha := digit v hp a
  change (q:ℤ) ∣ WithZero.log (v.valuation L ((τ^n) (x:L))) -
    WithZero.log (v.valuation L (x:L)) at ha
  rw [motion (τ^n) v u hρ.symm,←he] at ha
  have c : act q S (powerClass q x) / powerClass q (x^b) ∈ supported p q L := by
    rw [wt,map_pow,div_self']
    exact (supported p q L).one_mem
  rw [component] at c
  have hc := digit v hp c
  rw [Units.val_pow_eq_pow_val,map_pow,WithZero.log_pow,nsmul_eq_mul] at hc
  have h : (q:ℤ) ∣ ((b:ℤ)-1) * WithZero.log (v.valuation L (x:L)) := by
    rw [sub_mul,one_mul]
    convert dvd_sub ha hc using 1
    change _ = _ - (WithZero.log (v.valuation L (S (x:L))) - _)
    ring
  apply ((Nat.prime_iff_prime_int.mp hq.out).dvd_mul.mp h).resolve_left
  rwa [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,Int.cast_one,sub_eq_zero]

#print axioms digit
#print axioms iterate
#print axioms under
#print axioms value
end
end Proofs.Beal.VariableOrbitUnitVector
