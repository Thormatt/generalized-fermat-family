module

public import Proofs.Beal.VariableOrbitRankCross
import Mathlib.Tactic

/-! # Paired affine coordinates at infinity

The arguments x and y stand for z^a and z^i. The two labels on an edge use
x*y and x/y. The same multiplier in the affine identity works for every y.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankProduct
noncomputable section

open VariableOrbitRankCross
variable {K : Type*} [Field K]

def δ (x : K) : K := (1-x)*(1-x⁻¹)
def r (x : K) : K := (1+x)/(1-x)
def Y (D S x : K) : K := D + S * r x
def R (x y : K) : K := r (x*y) + r (x/y)
def Z (D S x y : K) : K := Y D S (x*y) * Y D S (x/y)

theorem invert (x : K) (hx : x ≠ 0) : r (x⁻¹) = -r x := by
  by_cases h : x = 1
  · simp [h,r]
  have h₁ := sub_ne_zero.mpr (Ne.symm h)
  have h₂ := sub_ne_zero.mpr (Ne.symm (inv_ne_one.mpr h))
  unfold r
  rw [← neg_div, div_eq_div_iff h₂ h₁]
  field_simp
  ring

theorem linear (a b x : K) (ne : x ≠ 1) :
    Y (a-b) (a+b) x = 2*(a+b*x)/(1-x) := by
  have h := sub_ne_zero.mpr (Ne.symm ne)
  unfold Y r
  field_simp
  ring

theorem factor (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    (1-x*y)*(1-x/y) = x*(δ y-δ x) := by
  unfold δ
  field_simp
  ring

theorem paired (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) (ne : δ y ≠ δ x) :
    R x y = (2*(1-x^2)/x)/(δ y-δ x) := by
  have h := mul_ne_zero hx (sub_ne_zero.mpr ne)
  rw [← factor x y hx hy] at h
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h
  unfold R r
  rw [div_add_div _ _ h₁ h₂, div_div, ← factor x y hx hy]
  congr 1
  field_simp
  ring

theorem addition (a b : K) (ha : 1-a ≠ 0) (hb : 1-b ≠ 0) (hc : 1-a*b ≠ 0) :
    r a * r b + 1 = r (a*b) * (r a + r b) := by
  unfold r
  field_simp
  ring

theorem product (x y : K) (hx : x ≠ 0) (hy : y ≠ 0)
    (ne : δ y ≠ δ x) (sq : x^2 ≠ 1) :
    r (x*y) * r (x/y) + 1 = r (x^2) * R x y := by
  have h := mul_ne_zero hx (sub_ne_zero.mpr ne)
  rw [← factor x y hx hy] at h
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h
  have h₃ := sub_ne_zero.mpr (Ne.symm sq)
  have hxy : x*y*(x/y) = x^2 := by field_simp
  exact (addition (x*y) (x/y) h₁ h₂ (hxy.symm ▸ h₃)).trans (by rw [hxy]; rfl)

theorem affine (D S x y : K) (hx : x ≠ 0) (hy : y ≠ 0)
    (ne : δ y ≠ δ x) (sq : x^2 ≠ 1) :
    Z D S x y = D^2-S^2+S*(D+S*r (x^2))*R x y := by
  have h := product x y hx hy ne sq
  unfold Z Y
  unfold R at h ⊢
  linear_combination S^2 * h

theorem ratio (x j k l : K) (hx : x ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) (hl : l ≠ 0)
    (ja : δ j ≠ δ x) (ka : δ k ≠ δ x) (la : δ l ≠ δ x)
    (jk : δ j ≠ δ k) (sq : x^2 ≠ 1) (two : (2:K) ≠ 0) :
    (R x l - R x k)/(R x j - R x k) = cross (δ x) (δ j) (δ k) (δ l) := by
  rw [paired x j hx hj ja, paired x k hx hk ka, paired x l hx hl la]
  apply pole _ _ _ _ _ ja ka la jk
  exact div_ne_zero (mul_ne_zero two (sub_ne_zero.mpr (Ne.symm sq))) hx

theorem interpolate (D S x j k l : K)
    (hx : x ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) (hl : l ≠ 0)
    (ja : δ j ≠ δ x) (ka : δ k ≠ δ x) (la : δ l ≠ δ x)
    (jk : δ j ≠ δ k) (sq : x^2 ≠ 1) (two : (2:K) ≠ 0) :
    Z D S x l = cross (δ x) (δ j) (δ k) (δ l) * Z D S x j +
      (1-cross (δ x) (δ j) (δ k) (δ l)) * Z D S x k := by
  rw [← ratio x j k l hx hj hk hl ja ka la jk sq two,
    affine D S x j hx hj ja sq, affine D S x k hx hk ka sq, affine D S x l hx hl la sq]
  apply VariableOrbitRankCross.affine
  rw [paired x j hx hj ja, paired x k hx hk ka,
    ne_eq, div_eq_div_iff (sub_ne_zero.mpr ja) (sub_ne_zero.mpr ka)]
  have nc := div_ne_zero (mul_ne_zero two (sub_ne_zero.mpr (Ne.symm sq))) hx
  exact fun e => jk (sub_left_inj.mp (mul_left_cancel₀ nc e).symm)

#print axioms invert
#print axioms linear
#print axioms factor
#print axioms paired
#print axioms product
#print axioms affine
#print axioms ratio
#print axioms interpolate

end
end Proofs.Beal.VariableOrbitRankProduct
