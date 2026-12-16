module

public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic

/-! # The common cross ratio for the four choices of origin

The fractional linear substitution is allowed to have its pole at the
first label.  The three other labels must avoid the pole.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankCross
noncomputable section

variable {K : Type*} [Field K]

def cross (a j k l : K) : K := (l-k)*(j-a) / ((j-k)*(l-a))

theorem klein (a j k l : K) :
    cross j a l k = cross a j k l ∧
    cross k l a j = cross a j k l ∧
    cross l k j a = cross a j k l := by
  unfold cross
  refine ⟨?_,?_,?_⟩ <;> congr 1 <;> ring

theorem swap (a j k l : K) : cross a l k j = (cross a j k l)⁻¹ := by
  unfold cross
  rw [inv_div]

theorem complement (a j k l : K) (jk : j ≠ k) (la : l ≠ a) :
    1 - cross a j k l = (j-l)*(k-a)/((j-k)*(l-a)) := by
  unfold cross
  have h := mul_ne_zero (sub_ne_zero.mpr jk) (sub_ne_zero.mpr la)
  field_simp
  ring

theorem choose (a j k l : K) (three : (3 : K) ≠ 0) :
    2*cross a j k l - 1 ≠ 0 ∨ 2*cross a l k j - 1 ≠ 0 := by
  rw [swap a j k l]
  by_cases h : 2*cross a j k l - 1 = 0
  · have inv : (cross a j k l)⁻¹ = 2 := (inv_eq_of_mul_eq_one_left (sub_eq_zero.mp h))
    right
    rw [inv, show (2:K)*2-1 = 3 by ring]
    exact three
  · exact Or.inl h

theorem pole (a j k l c : K) (ja : j ≠ a) (ka : k ≠ a) (la : l ≠ a)
    (jk : j ≠ k) (hc : c ≠ 0) :
    (c/(l-a) - c/(k-a)) / (c/(j-a) - c/(k-a)) = cross a j k l := by
  have hj := sub_ne_zero.mpr ja
  have hk := sub_ne_zero.mpr ka
  have hl := sub_ne_zero.mpr la
  have hd := sub_ne_zero.mpr jk
  have hn : c/(j-a) - c/(k-a) ≠ 0 := by
    rw [sub_ne_zero, ne_eq, div_eq_div_iff hj hk]
    exact fun h => jk (sub_left_inj.mp (mul_left_cancel₀ hc h).symm)
  unfold cross
  rw [div_eq_div_iff hn (mul_ne_zero hd hl)]
  field_simp
  ring

theorem affine (j k l D E : K) (jk : j ≠ k) :
    D+E*l = ((l-k)/(j-k))*(D+E*j) + (1-(l-k)/(j-k))*(D+E*k) := by
  have h := sub_ne_zero.mpr jk
  field_simp
  ring

theorem quotient (C U V W : K) (h : W = C*U+(1-C)*V) (nz : W ≠ 0) :
    C*U/W * (1-C*U/W) = C*(1-C)*(U*V/W^2) := by
  field_simp
  rw [h]
  ring

#print axioms klein
#print axioms swap
#print axioms complement
#print axioms choose
#print axioms pole
#print axioms affine
#print axioms quotient

end
end Proofs.Beal.VariableOrbitRankCross
