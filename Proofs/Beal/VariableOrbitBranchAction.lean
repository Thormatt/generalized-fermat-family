module

public import Proofs.Beal.VariableOrbitBranchUnit
import Mathlib.Tactic

/-! # Doubling the root in a power class

Any automorphism above doubling on the p-th root suffices. Returning
to the inverse root also fixes the class of 1-z, since the factor
(-z)⁻¹ has a q-th root in the base.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBranchAction
noncomputable section
open VariableCusp VariableCover VariableLocalization VariableOrbitBranchUnit
open VariableExclusion (powerClass)
set_option maxHeartbeats 800000

variable {p : ℕ} [Fact p.Prime] {E L : Type*} [Field E] [Field L] {z : E}
  (ho : Odd p) (hz : IsPrimitiveRoot z p)

abbrev cl (q : ℕ) (i : E →+* L) : Eˣ →* PowerClasses q L :=
  (powerMap q i).comp (powerClass q)

section Rotate
variable (q : ℕ) (i : E →+* L) (ρ : L ≃+* L)
  (rot : ρ (i z) = (i z)^2)
local notation "R" => powerMap q ρ.toRingHom

theorem rotate {x y : Eˣ} (e : ρ (i (x:E)) = i (y:E)) :
    R (cl q i x) = cl q i y :=
  congrArg (powerClass q)
    (show Units.map ρ.toMonoidHom (Units.map i.toMonoidHom x) =
      Units.map i.toMonoidHom y from Units.ext e)

include rot in
theorem twice : R (cl q i (H hz)) = cl q i (H₂ ho hz) := by
  apply rotate
  change ρ (i (1-z)) = i (1-z^2)
  rw [map_sub,map_one,map_sub,map_one,rot,map_sub,map_one,map_pow]

include rot in
theorem four : R (R (cl q i (H hz))) = cl q i (H₄ ho hz) := by
  rw [twice ho hz q i ρ rot]
  apply rotate
  change ρ (i (1-z^2)) = i (1-(z^2)^2)
  simp only [map_sub,map_one,map_pow,rot]

include rot in
theorem target : cl q i (D ho hz) =
    ((cl q i (H hz)^2 * R (R (cl q i (H hz)))) / R (cl q i (H hz))^3)^2 := by
  rw [four ho hz q i ρ rot,twice ho hz q i ρ rot,D,map_pow,map_div,map_mul,map_pow,map_pow]

theorem iterate (x : Eˣ) (n : ℕ) :
    R^[n] (cl q i x) = powerClass q
      (Units.map (ρ^n).toMonoidHom (Units.map i.toMonoidHom x)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,pow_succ']
    rfl

include rot in
theorem image (n : ℕ) : (ρ^n) (i z) = (i z)^(2^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,pow_one];rfl
  | succ n ih =>
    rw [pow_succ',pow_succ' (2:ℕ)]
    change ρ ((ρ^n) (i z)) = _
    rw [ih,map_pow,rot,←pow_mul]

variable [CharZero E]

theorem fixed {br : Branch} (h : br ≠ .axis) :
    R (cl q i (constant q hz br)) = cl q i (constant q hz br) := by
  apply rotate
  change ρ (i (((2 * br.scale p q (disc z))⁻¹)^2)) =
    i (((2 * br.scale p q (disc z))⁻¹)^2)
  cases br with
  | axis => exact (h rfl).elim
  | unramified | ramified =>
    simp only [Branch.scale,map_pow,map_inv₀,map_mul,map_ofNat,map_div₀,map_natCast]

end Rotate

variable {q : ℕ} [Fact q.Prime] (hq : Odd q) (ne : p ≠ q)
  (i : E →+* L) (ρ : L ≃+* L) (rot : ρ (i z) = (i z)^2)
local notation "R" => powerMap q ρ.toRingHom
local notation "h" => cl q i (H hz)
include hq ne rot

theorem branch [CharZero E] (br : Branch) :
    cl q i (η q ho hz br) = (h/R h)^2 ∨
    ∃ c, R c=c ∧ cl q i (η q ho hz br) = (h^2/R h)^2*c := by
  rw [twice ho hz q i ρ rot]
  by_cases a : br = .axis
  · subst br
    left
    have e : cl q i (η q ho hz .axis) = cl q i ((H hz/H₂ ho hz)^2) :=
      congrArg (powerMap q i) (axis ho hz hq ne)
    rw [e,map_pow,map_div]
  · refine .inr ⟨_,fixed hz q i ρ a,?_⟩
    rw [infinity ho hz q br,map_mul,map_pow,map_div,map_pow]

theorem period (n : ℕ) (hn : 2^n ≡ 1 [MOD p] ∨ 2^n+1 ≡ 0 [MOD p]) :
    R^[n] h = h := by
  rw [iterate]
  change _ = powerClass q (Units.map i.toMonoidHom (H hz))
  apply class_eq.mpr
  change ∃ y : L, (ρ^n) (i (1-z)) = i (1-z)*y^q
  rw [map_sub,map_one,map_sub,map_one,image i ρ rot]
  have w := hz.map_of_injective i.injective
  rcases hn with a|a
  · refine ⟨1,?_⟩
    rw [pow_eq_pow_of_modEq a w.pow_eq_one,pow_one,one_pow,mul_one]
  · obtain ⟨u,e⟩ := neg_root hz hq ne
    have inv : (i z)^(2^n)=(i z)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [←pow_succ,pow_eq_pow_of_modEq a w.pow_eq_one,pow_zero]
    refine ⟨(i u)⁻¹,?_⟩
    rw [inv,inv_pow,←map_pow,e,map_neg,inv_neg]
    have nz := w.ne_zero (Fact.out : p.Prime).ne_zero
    field_simp
    ring

#print axioms target
#print axioms branch
#print axioms period
end
end Proofs.Beal.VariableOrbitBranchAction
