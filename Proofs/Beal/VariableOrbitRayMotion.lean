module

public import Proofs.Beal.VariableOrbitRayLocal
public import Proofs.Beal.VariableOrbitRayObstruction
import Mathlib.Tactic

/-! # Recover the motion exponent from a difference of Witt digits -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayMotion
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableCover VariableLocalization VariableCusp VariableWitt VariableAmbient
open VariableOrbitLastPreimage (offset)
open VariableOrbitSumFrobenius (increment)
variable {q : ℕ} [Fact q.Prime]
    {M : Type*} [Field M] [Finite M] [CharP M q] (i : ZMod q →+* M)
local notation "φ" => VariableOrbitWittInclude.ext q (frobenius M q)
local notation "Dg" => Reads q (ρ q M) (incl q M)
local notation "Q" => ZMod q

theorem sign {G : Type*} [CommGroup G] (f : G →* G) (k : ℕ) (a : G) :
    increment f (offset k true a)=(f a/a)^((-1:ℤ)^k) := by
  simp [increment,offset,map_zpow,div_zpow]

def scale (k : ℕ) (m : ℤ) (u : Q) : Q := -((-1:Q)^k)*u/m

theorem nz {u : Q} {m : ℤ} (k : ℕ) (hm : ¬(q:ℤ) ∣ m) (hu : u≠0) : scale k m u≠0 :=
  div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero k (neg_ne_zero.mpr one_ne_zero))) hu)
    (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hm)

theorem forced (odd : Odd q) {d A : PowerClasses q (T q M)} {s x : M} {u R : Q}
    {h k : ℕ} {m : ℤ} (hm : ¬(q:ℤ) ∣ m)
    (hd : Dg d s) (ha : Dg A x) (hs : s≠0) (dx : x^q-x= -s*i (u*R))
    (eq : (d^h)^m=increment (powerMap q φ) (offset k true A)) :
    (h:Q)=scale k m u * R := by
  rw [sign] at eq
  have r := ((hd.pow h).zpow m).div ((VariableOrbitMotionDigit.increment ha).zpow ((-1:ℤ)^k))
  rw [eq,div_self'] at r
  have e := sub_eq_zero.mp (VariableSplitWitt.detect odd _ r)
  rw [zsmul_eq_mul,nsmul_eq_mul,zsmul_eq_mul,dx] at e
  have nn : (m:Q)≠0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hm
  rw [scale,div_mul_eq_mul_div,eq_div_iff nn]
  apply i.injective
  apply mul_right_cancel₀ hs
  push_cast at e
  simp only [map_mul,map_neg,map_pow,map_one,map_natCast,map_intCast] at e ⊢
  linear_combination e

#print axioms nz
#print axioms forced

end
end Proofs.Beal.VariableOrbitRayMotion
