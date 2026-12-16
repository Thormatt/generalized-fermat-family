module

public import Proofs.Beal.VariableOrbitProjectChartIdeal
import Mathlib.Tactic

/-! # Division in the original affine class group from a single interpolation relation -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectRelation
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial
open VariableCover (Cover pointIdealClass pointElement)
open VariableOrbitProjectPoint (Coordinates)
open VariableOrbitProjectChart (Chart)
open VariableOrbitProjectChartIdeal (inverse principal)
open scoped nonZeroDivisors

variable {k : Type*} [Field k] {q : ℕ} [NeZero q] {d A B b : k} {f : k[X]}
    [IsDedekindDomain (Cover q d)] (c : Chart q d A B b f)
local notation "J" => ClassGroup (Cover q d)
local notation "pt" => VariableOrbitProjectPoint.point f

def cl (c : Chart q d A B b f) {a v : k} (e : f.eval a=v^2) : J :=
  pointIdealClass (b+A*a) (B*v) (c.point e)

theorem opposite {a v : k} (e : f.eval a=v^2) (simple : f.derivative.eval a≠0) :
    cl c (a:=a) (v:=-v) (by rw [neg_sq];exact e)=(cl c e)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  obtain ⟨z,hz⟩ := inverse c e simple
  rw [cl,cl,pointIdealClass,pointIdealClass,←map_mul,ClassGroup.mk0_eq_one_iff]
  exact ⟨⟨z,hz⟩⟩

theorem branch {a : k} (e : f.eval a=(0:k)^2) (simple : f.derivative.eval a≠0) :
    (cl c e)^2=1 := by
  have h := opposite c e simple
  simp only [neg_zero] at h
  rw [sq,←div_inv_eq_mul,div_eq_one]
  exact h

theorem divide {I : Type*} [Fintype I] {a v a' v' : I → k}
    (e : ∀ i, f.eval (a i)=(v i)^2) (e' : ∀ i, f.eval (a' i)=(v' i)^2)
    (simple : ∀ i, f.derivative.eval (a' i)≠0)
    {z : Coordinates f} (eq : (∏ i, pt (a i) (v i)^q * pt (a' i) (-(v' i)))=Ideal.span {z}) :
    (∏ i, cl c (e i))^q = ∏ i, cl c (e' i) := by
  let D (i : I) := pointElement (b+A*a i) (B*v i) (c.point (e i))
  let F (i : I) := pointElement (b+A*a' i) (B*(-v' i)) (c.point (by rw [neg_sq];exact e' i))
  have h : ClassGroup.mk0 (∏ i, D i ^ q * F i) = 1 := by
    rw [ClassGroup.mk0_eq_one_iff]
    refine ⟨⟨c.toCover z,?_⟩⟩
    change (nonZeroDivisors (Ideal (Cover q d))).subtype (∏ i, D i ^ q * F i) = _
    simp only [map_prod,map_mul,map_pow]
    exact principal c e e' eq
  have hF (i : I) : ClassGroup.mk0 (F i)=(cl c (e' i))⁻¹ := opposite c (e' i) (simple i)
  have hD (i : I) : ClassGroup.mk0 (D i)=cl c (e i) := rfl
  simp only [map_prod,map_mul,map_pow,hD,hF,Finset.prod_mul_distrib,Finset.prod_inv_distrib,
    Finset.prod_pow,←div_eq_mul_inv,div_eq_one] at h
  exact h

#print axioms opposite
#print axioms branch
#print axioms divide

end
end Proofs.Beal.VariableOrbitProjectRelation
