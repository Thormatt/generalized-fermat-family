module

public import Proofs.Beal.VariableOrbitTwinCross
public import Proofs.Beal.VariableOrbitRankInfinityFactor
import Mathlib.Tactic

/-! # First Witt digit on the translated infinity chart

The common parameter is C = −z/(1+z²). Its product with 1−C has
logarithmic derivative 2 d(w²) + d(w³) − d(w) − 2 d(w⁴).
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinShift
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 7400

open VariableAmbient VariableWitt VariableCharacter VariableSplitLocal
open VariableOrbitTwinPoles (C denom)
open VariableOrbitTwinCross (factors ne complement unit)
open VariableOrbitRankInfinityPoint (beta)
open VariableOrbitRankInfinityFactor (At simple teich)
open VariableOrbitRankInfinityReduction (Red)
open VariableOrbitRankInfinityVisible (Bright)
open VariableOrbitRankInfinityWitt (units)
open VariableOrbitRayShiftDigit (D delta)
open VariableOrbitRayShiftDouble (d)

variable {p q g : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [Finite K] [CharP K q]
local notation "π" => ρ q K
local notation "ι" => incl q K

def digit (q : ℕ) [Fact q.Prime] [CharP K q] (w : K) :=
  2*d q (w^2)+d q (w^3)-d q w-2*d q (w^4)

variable {w : K} (hw : IsPrimitiveRoot w p)
include hw

omit hp in
theorem reduce (big : 7 ≤ p) : Red π ι (C (Z q w)) (C w) := by
  have x : Red π ι (Z q w) w := ⟨liftRoot q w,rfl,residue_liftRoot q w⟩
  exact x.neg.div (Red.one.add (x.pow 2)) units (denom hw big)

theorem product (odd : Odd q) (big : 7 ≤ p) :
    At (C (Z q w)*(1-C (Z q w))) (digit q w) := by
  obtain ⟨a,b,_⟩ := factors (Z_primitive q hw) big
  have z := teich (q:=q) hw 1
  have e₁ := simple (q:=q) hw (n:=1) (by decide) (by omega)
  have e₂ := simple (q:=q) hw (n:=2) (by decide) (by omega)
  have e₃ := simple (q:=q) hw (n:=3) (by decide) (by omega)
  have e₄ := simple (q:=q) hw (n:=4) (by decide) (by omega)
  rw [pow_one] at z
  rw [pow_one,pow_one] at e₁
  have h := (((z.neg odd).mul e₂).div e₄).mul ((e₃.mul e₂).div (e₁.mul e₄))
  rw [b,a]
  convert! h using 1
  unfold digit
  ring

theorem read (odd : Odd q) (big : 7 ≤ p) {c : W q K} (hc : ι c=C (Z q w)) :
    D (c*(1-c)) = digit q w := by
  obtain ⟨u,e,_,out⟩ := product hw odd big
  have eq : c*(1-c)=u := incl_injective q K (by rw [map_mul,map_sub,map_one,hc,e])
  exact eq.symm ▸ out

theorem shift_eq (hg : 2*g+1=q) (big : 7 ≤ p)
    {x y : W q K} (A : Disk q π x y) (e : ι A.β = beta g (C (Z q w))) :
    digit q w = -2 * (shift q (π A.E))^q := by
  have r := reduce (q:=q) hw big
  obtain ⟨_,hc,_⟩ := id r
  rw [←read hw (show Odd q from ⟨g,hg.symm⟩) big hc]
  exact VariableOrbitRankInfinityTest.formula A hg r (ne hw big) (complement hw big)
    (unit hw big) e hc

theorem local_test (hg : 2*g+1=q) (big : 7 ≤ p) :
    digit q w ≠ 0 ↔ Bright q (beta g (C (Z q w))) := by
  have r := reduce (q:=q) hw big
  have odd : Odd q := ⟨g,hg.symm⟩
  constructor
  · intro live
    apply (VariableOrbitRankInfinityTest.unit_test hg r (ne hw big)
      (complement hw big) (unit hw big)).mp
    obtain ⟨c,hc,_⟩ := id r
    refine ⟨c,hc,?_⟩
    intro z
    have h := read hw odd big hc
    rw [D,z,zero_div] at h
    exact live h.symm
  · rintro ⟨x,y,A,e,nz⟩
    rw [shift_eq hw hg big A e]
    exact mul_ne_zero (neg_ne_zero.mpr (VariableCusp.residue_two_ne hg)) (pow_ne_zero _ nz)

#print axioms reduce
#print axioms product
#print axioms read
#print axioms shift_eq
#print axioms local_test

end
end Proofs.Beal.VariableOrbitTwinShift
