module

public import Proofs.Beal.VariableOrbitProjectChart
public import Proofs.Beal.VariableOrbitProjectPair
import Mathlib.Tactic

/-! # Transport the point ideals and their principal products across a chart -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectChartIdeal
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial
open VariableCover (Cover constMap x y pointIdeal point_generators)
open VariableOrbitProjectPoint (Coordinates atX ordinate atV atV_X atV_C)
open VariableOrbitProjectChart (Chart)
open VariableOrbitProjectChart.Chart (sub sub_C sub_X)

variable {k : Type*} [Field k] {q : ℕ} {d A B b : k} {f : k[X]}
    (c : Chart q d A B b f)
local notation "ι" => constMap q d
local notation "xx" => x q d
local notation "yy" => y q d
local notation "pt" => VariableOrbitProjectPoint.point f

theorem horizontal (s : k) :
    c.toCover (atX f (X-C s))=ι A⁻¹ * (xx-ι (b+A*s)) := by
  rw [c.poly,map_sub,sub_X,sub_C,map_add,map_mul]
  have e : ι A⁻¹ * ι A=1 := by rw [←map_mul,inv_mul_cancel₀ c.ha,map_one]
  linear_combination ι s * e

theorem vertical (s : k) :
    c.toCover (atV f (X-C s))=ι B⁻¹ * (yy-ι (B*s)) := by
  rw [map_sub,atV_X,atV_C,map_sub,c.vertical,c.poly,sub_C,map_mul]
  have e : ι B⁻¹ * ι B=1 := by rw [←map_mul,inv_mul_cancel₀ c.hb,map_one]
  linear_combination ι s * e

theorem transport {a v : k} (e : f.eval a=v^2) :
    (pt a v).map c.toCover = pointIdeal (b+A*a) (B*v) (c.point e) := by
  rw [VariableOrbitProjectPoint.point,point_generators,Ideal.map_span,Set.image_insert_eq,
    Set.image_singleton,horizontal,vertical,Ideal.span_insert,Ideal.span_insert,
    Ideal.span_singleton_mul_left_unit ((isUnit_iff_ne_zero.mpr (inv_ne_zero c.ha)).map ι),
    Ideal.span_singleton_mul_left_unit ((isUnit_iff_ne_zero.mpr (inv_ne_zero c.hb)).map ι)]

theorem inverse {a v : k} (e : f.eval a=v^2) (simple : f.derivative.eval a≠0) :
    ∃ z, pointIdeal (b+A*a) (B*v) (c.point e) *
        pointIdeal (b+A*a) (B*(-v)) (c.point (by rw [neg_sq];exact e))=Ideal.span {z} := by
  refine ⟨c.toCover (atX f (X-C a)),?_⟩
  rw [←transport c e,←transport c (v:=-v) (by rw [neg_sq];exact e),←Ideal.map_mul,
    VariableOrbitProjectPair.pair e simple,Ideal.map_span,Set.image_singleton]

theorem principal {I : Type*} [Fintype I] {a v a' v' : I → k}
    (e : ∀ i, f.eval (a i)=(v i)^2) (e' : ∀ i, f.eval (a' i)=(v' i)^2)
    {z : Coordinates f} (eq : (∏ i, pt (a i) (v i)^q * pt (a' i) (-(v' i)))=Ideal.span {z}) :
    (∏ i, pointIdeal (b+A*a i) (B*v i) (c.point (e i))^q *
      pointIdeal (b+A*a' i) (B*(-v' i)) (c.point (by rw [neg_sq];exact e' i))) =
        Ideal.span {c.toCover z} := by
  have h := congrArg (Ideal.map c.toCover) eq
  rw [Ideal.map_span,Set.image_singleton] at h
  rw [←h]
  change _ = Ideal.mapHom c.toCover (∏ i, pt (a i) (v i)^q * pt (a' i) (-(v' i)))
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  change _ = Ideal.map c.toCover (pt (a i) (v i)^q * pt (a' i) (-(v' i)))
  rw [Ideal.map_mul,Ideal.map_pow,transport c (e i),
    transport c (v:=-v' i) (by rw [neg_sq];exact e' i)]

#print axioms transport
#print axioms inverse
#print axioms principal

end
end Proofs.Beal.VariableOrbitProjectChartIdeal
