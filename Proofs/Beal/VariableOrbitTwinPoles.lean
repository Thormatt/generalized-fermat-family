module

public import Proofs.Beal.VariableOrbitRankProduct
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-! # Two translated triples of individual factors at infinity

Use the four labels 0, 1, 2, 4 with either 0 or 2 as pole.
Both translations give the same affine interpolation coefficient.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinPoles
noncomputable section
set_option maxHeartbeats 1500000

open VariableOrbitRankProduct (r Y invert)
variable {K F : Type*} [Field K] [Field F]

def j (o : Bool) (z : K) := if o then z^2 else z
def k (o : Bool) (z : K) := if o then (z^2)⁻¹ else z^2
def l (o : Bool) (z : K) := if o then z⁻¹ else z^4
def C (z : K) := -z / (1+z^2)
def V (o : Bool) (z : K) := r (j o z) - r (k o z)

section Maps
variable (f : K →+* F)

theorem map_j (o : Bool) (z : K) : f (j o z) = j o (f z) := by
  cases o <;> simp [j]

theorem map_k (o : Bool) (z : K) : f (k o z) = k o (f z) := by
  cases o <;> simp [k]

theorem map_l (o : Bool) (z : K) : f (l o z) = l o (f z) := by
  cases o <;> simp [l]

theorem map_r (z : K) : f (r z) = r (f z) := by
  simp [r]

theorem map_Y (D S z : K) : f (Y D S z) = Y (f D) (f S) (f z) := by
  rw [Y,map_add,map_mul,map_r,Y]

theorem map_V (o : Bool) (z : K) : f (V o z) = V o (f z) := by
  rw [V,map_sub,map_r,map_r,map_j,map_k,V]

end Maps

variable {p : ℕ} [hp : Fact p.Prime] {z : K} (hz : IsPrimitiveRoot z p)
include hz

theorem labels (big : 7 ≤ p) (o : Bool) :
    IsPrimitiveRoot (j o z) p ∧ IsPrimitiveRoot (k o z) p ∧ IsPrimitiveRoot (l o z) p := by
  have primitive (i : ℕ) (pos : 0 < i) (small : i<p) : IsPrimitiveRoot (z^i) p :=
    hz.pow_of_coprime i (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos small)).symm
  have h := primitive 2 (by decide) (by omega)
  cases o
  · exact ⟨hz,h,primitive 4 (by decide) (by omega)⟩
  · exact ⟨h,h.inv,hz.inv⟩

omit hp in
theorem denom (big : 7 ≤ p) : 1+z^2 ≠ 0 := by
  intro h
  apply (show z^4 ≠ 1 from hz.pow_ne_one_of_pos_of_lt (by decide) (by omega))
  linear_combination (z^2-1)*h

theorem affine (big : 7 ≤ p) (o : Bool) :
    r (l o z) = C z * r (j o z) + (1-C z) * r (k o z) := by
  have nn := hz.ne_zero hp.out.ne_zero
  have e₁ := sub_ne_zero.mpr (hz.ne_one hp.out.one_lt).symm
  have e₂ : 1-z^2 ≠ 0 :=
    sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt (by decide) (by omega)).symm
  have e₄ : 1-z^4 ≠ 0 :=
    sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt (by decide) (by omega)).symm
  have dp := denom hz big
  cases o
  · change r (z^4) = C z * r z + (1-C z) * r (z^2)
    unfold C r
    field_simp
    ring
  · change r (z⁻¹) = C z * r (z^2) + (1-C z) * r ((z^2)⁻¹)
    rw [invert z nn,invert _ (pow_ne_zero 2 nn)]
    unfold C r
    field_simp
    ring

theorem interpolate (big : 7 ≤ p) (o : Bool) (D S : K) :
    Y D S (l o z) = C z * Y D S (j o z) + (1-C z) * Y D S (k o z) := by
  unfold Y
  rw [affine hz big]
  ring

#print axioms labels
#print axioms affine
#print axioms interpolate

end
end Proofs.Beal.VariableOrbitTwinPoles
