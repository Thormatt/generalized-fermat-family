module

public import Proofs.Beal.VariableOrbitRayAuxDetect
import Mathlib.Tactic

/-! # Real roots from the two equation-specific unit tests -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayAuxRoots
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableRealFactor VariableRealUnit VariableUnits
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCMField K] {z : K} (hz : IsPrimitiveRoot z p)
open VariableOrbitRayAuxDetect (Detect)
include hz

/- As in VariableRealUnit, retaining the equation and coprimality through
the last call to detection. -/
theorem axis_root (hpo : Odd p) (classes : NormClasses q K) (detect : Detect hz q)
    {a b c : ℤ} (hab : IsCoprime a b) (he : a^p+b^p = c^q)
    (hs : ¬ (p : ℤ) ∣ a+b) (ha : (q : ℤ)^2 ∣ a*b) :
    ∃ y : O K, quadratic hz a b = y^q := by
  have hcop : IsCoprime (a+b) (a*b) := IsCoprime.mul_right
    (by simpa using hab.symm.mul_add_left_left 1) (by simpa using hab.add_mul_left_left 1)
  have hq' : ¬ (q : ℤ) ∣ (a+b)^2 := by
    have prime := Nat.prime_iff_prime_int.mp hq.out
    intro h
    exact prime.not_isUnit (hcop.isUnit_of_dvd' (prime.dvd_of_dvd_pow h)
      ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans ha))
  obtain ⟨ε,w,hQ⟩ := unit_representation hz hpo classes hab he (e:=0) (.inl rfl) (by simp [hs])
  rw [pow_zero,one_mul] at hQ
  suffices ∃ y : O K, (p:O K)^0*quadratic hz a b = 1*y^q by simpa using this
  refine detect hab (H:=1) (.inl rfl) 0 (ε:=ε) (w:=w) hq' ?_ (by simpa using hQ)
  rw [← hQ,quadratic,Int.cast_pow,Int.cast_add,sub_right_comm,sub_self,zero_sub]
  have ha' := map_dvd (Int.castRingHom (O K)) ha
  simp only [Int.coe_castRingHom,Int.cast_pow,Int.cast_mul,Int.cast_natCast] at ha'
  exact dvd_neg.mpr (dvd_mul_of_dvd_right ha' _)

theorem diagonal_root (cop : q.Coprime p) (detect : Detect hz q)
    {a b : ℤ} (hab : IsCoprime a b) {ε : (O K)ˣ} {w : O K} (n : ℕ)
    (hd : (q : ℤ)^2 ∣ a+b) (hu : ¬ (q : ℤ) ∣ a*b)
    (hQ : (p : O K)^n * quadratic hz a b = delta hz * ((ε : O K)*w^q)) :
    ∃ y : O K, (p : O K)^n * quadratic hz a b = delta hz * y^q := by
  have hr : ¬ (q : ℤ) ∣ -((p : ℤ)^n*(a*b)) := by
    rw [dvd_neg]
    intro h
    have prime := Nat.prime_iff_prime_int.mp hq.out
    exact prime.not_isUnit (cop.isCoprime.isUnit_of_dvd' dvd_rfl
      (prime.dvd_of_dvd_pow ((prime.dvd_or_dvd h).resolve_right hu)))
  have hcop : IsCoprime ((q : O K)^2) (delta hz) := by
    have h : IsCoprime (q : O K) (p : O K) := by
      simpa using cop.isCoprime.intCast (R := O K)
    exact h.pow.of_isCoprime_of_dvd_right (delta_dvd hz)
  have congr : (q : O K)^2 ∣ (ε : O K)*w^q - ((-((p : ℤ)^n*(a*b))) : ℤ) := by
    apply hcop.dvd_of_dvd_mul_left
    rw [mul_sub,← hQ,quadratic]
    push_cast
    have hd' := map_dvd (Int.castRingHom (O K)) hd
    simp only [Int.coe_castRingHom,Int.cast_add,Int.cast_pow,Int.cast_natCast] at hd'
    convert dvd_mul_of_dvd_right
      (hd'.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) ((p:O K)^n) using 1
    ring
  exact detect hab (.inr rfl) n hr congr hQ

theorem unramified_root (hpo : Odd p) (cop : q.Coprime p)
    (classes : NormClasses q K) (detect : Detect hz q)
    {k m : ℕ} (hk : (p-1)*k = 1+q*m)
    {a b c : ℤ} (hab : IsCoprime a b) (he : a^p+b^p = c^q)
    (hs : ¬ (p : ℤ) ∣ a+b) (hd : (q : ℤ)^2 ∣ a+b) (hu : ¬ (q : ℤ) ∣ a*b) :
    ∃ y : O K, (p : O K)^(2*k) * quadratic hz a b = delta hz * y^q := by
  obtain ⟨ε,w,hQ⟩ := unit_representation hz hpo classes hab he (e:=0) (.inl rfl) (by simp [hs])
  rw [pow_zero,one_mul] at hQ
  obtain ⟨v,hv⟩ := ramification_scale hz
  apply diagonal_root hz cop detect hab (ε := v^k*ε) (w := (delta hz)^m*w) (2*k) hd hu
  rw [hQ,pow_mul,← hv,mul_pow,← pow_mul,hk,pow_add,pow_one,
    Units.val_mul,Units.val_pow_eq_pow_val,mul_pow ((delta hz)^m),← pow_mul,Nat.mul_comm m q]
  ring

theorem ramified_root (hpo : Odd p) (cop : q.Coprime p)
    (classes : NormClasses q K) (detect : Detect hz q)
    {a b c : ℤ} (hab : IsCoprime a b) (he : a^p+b^p = c^q)
    (hs : (p : ℤ) ∣ a+b) (hd : (q : ℤ)^2 ∣ a+b) (hu : ¬ (q : ℤ) ∣ a*b) :
    ∃ y : O K, quadratic hz a b = delta hz * y^q := by
  obtain ⟨ε,w,hQ⟩ := unit_representation hz hpo classes hab he (e:=1) (.inr rfl) (by simp [hs])
  simpa only [pow_zero,one_mul] using
    diagonal_root hz cop detect hab (ε:=ε) (w:=w) 0 hd hu (by simpa using hQ)

#print axioms axis_root
#print axioms diagonal_root
#print axioms unramified_root
#print axioms ramified_root

end
end Proofs.Beal.VariableOrbitRayAuxRoots
