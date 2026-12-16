module

public import Proofs.Beal.VariableOrbitProjectPoint
public import Proofs.Beal.VariablePoint
import Mathlib.Tactic

/-! # Changing scaled double cover coordinates in the split affine ring -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectChart
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial
open VariableCover (Cover constMap x y)
open VariableOrbitProjectPoint (Coordinates atX ordinate)

variable {k : Type*} [Field k] {q : ℕ} {d A B b : k} {f : k[X]}

/-- Original coordinates are x=b+A*X and y=B*V. -/
structure Chart (q : ℕ) (d A B b : k) (f : k[X]) : Prop where
  ha : A≠0
  hb : B≠0
  eq : C B^2 * f = (C b + C A*X)^q + C d

namespace Chart
variable (c : Chart q d A B b f)
local notation "ι" => constMap q d
local notation "xx" => x q d
local notation "yy" => y q d

def sub (q : ℕ) (d A b : k) : k[X] →+* Cover q d :=
  eval₂RingHom (constMap q d) (constMap q d A⁻¹ * (x q d - constMap q d b))

theorem sub_X : sub q d A b X=ι A⁻¹ * (xx-ι b) := eval₂_X ..
theorem sub_C (s : k) : sub q d A b (C s)=ι s := eval₂_C ..

include c

theorem equation : sub q d A b f = (ι B⁻¹ * yy)*(ι B⁻¹ * yy) := by
  have e := congrArg (sub q d A b) c.eq
  simp only [map_mul,map_pow,map_add,sub_C,sub_X] at e
  have xa : ι b+ι A*(ι A⁻¹*(xx-ι b))=xx := by
    rw [←mul_assoc,←map_mul,mul_inv_cancel₀ c.ha,map_one,one_mul,add_sub_cancel]
  rw [xa,VariableCover.x_pow] at e
  have h : (ι B)^2 * sub q d A b f = yy^2 := by
    rw [e]
    change (algebraMap k[X] (Cover q d)) (X^2-C d) + (algebraMap k[X] _) (C d) = _
    rw [map_sub,map_pow,sub_add_cancel]
    rfl
  rw [←sq,mul_pow,←h,←mul_assoc,←mul_pow,←map_mul,inv_mul_cancel₀ c.hb,map_one,one_pow,one_mul]

theorem point {a v : k} (h : f.eval a=v^2) : (b+A*a)^q=(B*v)^2-d := by
  have e := congrArg (eval a) c.eq
  simp only [eval_mul,eval_pow,eval_C,eval_add,eval_X,h] at e
  rw [mul_pow,e,add_sub_cancel_right]

def toCover (c : Chart q d A B b f) : Coordinates f →+* Cover q d where
  toFun z := sub q d A b z.re + sub q d A b z.im * (ι B⁻¹ * yy)
  map_zero' := by simp
  map_one' := by change sub q d A b 1+sub q d A b 0*(ι B⁻¹ * yy)=1;rw [map_one,map_zero,zero_mul,add_zero]
  map_add' z w := by simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,map_add,add_mul];ring
  map_mul' z w := by
    simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,map_add,map_mul,
      zero_mul,add_zero,c.equation]
    ring

theorem poly (p : k[X]) : c.toCover (atX f p) = sub q d A b p := by
  simp [toCover,atX]

theorem vertical : c.toCover (ordinate f) = ι B⁻¹ * yy := by
  simp [toCover,ordinate]

end Chart

#print axioms Chart.equation
#print axioms Chart.toCover
#print axioms Chart.point

end
end Proofs.Beal.VariableOrbitProjectChart
