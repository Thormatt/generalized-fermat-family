module

public import Proofs.Beal.VariableOrbitRayMotion
public import Proofs.Beal.VariableOrbitRayTrace
import Mathlib.Tactic

/-! # Recover a motion exponent from an entire residue-field traversal -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayTraceMotion
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableCover VariableLocalization VariableCusp VariableWitt VariableAmbient
open VariableOrbitLastPreimage (offset)
open VariableOrbitSumFrobenius (increment)
open VariableOrbitRayMotion (sign scale)
variable {q : ℕ} [Fact q.Prime]
    {K : Type*} [Field K] [Finite K] [Algebra (ZMod q) K]
    {M : Type*} [Field M] [Finite M] [CharP M q]
local notation "φ" => VariableOrbitWittInclude.ext q
  (iterateFrobenius M q (Module.finrank (ZMod q) K))
local notation "Dg" => Reads q (ρ q M) (incl q M)
local notation "Q" => ZMod q

theorem change_digit {A : PowerClasses q (T q M)} {x : M} (ha : Dg A x) :
    Dg (powerMap q φ A / A) (x^(Nat.card K)-x) := by
  rw [VariableOrbitRayTrace.size (q:=q),← iterateFrobenius_def]
  exact (VariableOrbitMotionDigit.transport _ ha).div ha

theorem forced (i : K →+* M) (odd : Odd q)
    {d A : PowerClasses q (T q M)} {s x : M} {u R : Q}
    {h k : ℕ} {m : ℤ} (hm : ¬(q:ℤ) ∣ m)
    (hd : Dg d s) (ha : Dg A x) (hs : s≠0)
    (dx : x^(Nat.card K)-x= -s*i (algebraMap Q K (u*R)))
    (eq : (d^h)^m=increment (powerMap q φ) (offset k true A)) :
    (h:Q)=scale k m u * R := by
  rw [sign] at eq
  have r := ((hd.pow h).zpow m).div ((change_digit (K:=K) ha).zpow ((-1:ℤ)^k))
  rw [eq,div_self'] at r
  have e := sub_eq_zero.mp (VariableSplitWitt.detect odd _ r)
  rw [zsmul_eq_mul,nsmul_eq_mul,zsmul_eq_mul,dx] at e
  have nn : (m:Q)≠0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hm
  rw [scale,div_mul_eq_mul_div,eq_div_iff nn]
  apply (algebraMap Q K).injective
  apply i.injective
  apply mul_right_cancel₀ hs
  push_cast at e
  simp only [map_mul,map_neg,map_pow,map_one,map_natCast,map_intCast] at e ⊢
  linear_combination e

#print axioms change_digit
#print axioms forced
end
end Proofs.Beal.VariableOrbitRayTraceMotion
