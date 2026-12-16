module

public import Proofs.Beal.VariableOrbitProjectIntegralPoint
public import Proofs.Beal.VariableOrbitDiagonalRestricted
import Mathlib.Tactic

/-! # From either simultaneous power equation to a single rationally scaled split point -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectEquation
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitProjectIntegralPoint (normalized)
variable {E : Type} [Field E] {q : ℕ}

theorem horizontal {z : E} (nz : z≠0) (plus : 1+z≠0) :
    ((1-z)/(1+z))^2 * (4-(2-(z+z⁻¹))) = -(2-(z+z⁻¹)) := by
  field_simp
  ring

theorem eta {z : E} (nz : z≠0) (plus : 1+z≠0) : 4-(2-(z+z⁻¹))≠0 := by
  rw [show 4-(2-(z+z⁻¹))=(1+z)^2/z by field_simp;ring]
  exact div_ne_zero (pow_ne_zero _ plus) nz

theorem conic {A B β δ h : E} (ns : A+B≠0) (rel : h^2*(4-δ) = -δ) :
    ((β*((A-B)/(A+B)*h))^2-β^2) * ((4-δ)*(A+B)^2) =
      -((2*β)^2)*((A+B)^2-δ*(A*B)) := by
  field_simp
  linear_combination β^2*(A-B)^2 * rel

theorem scaled {b y u P S Q η : E} (odd : Odd q) (nz : u≠0) (hu : S=P*u^q)
    {C : E} (shape : 2*b=P*C) (factor : C^2*Q=η*y^q) :
    (-y/u^2)^q * (η*S^2) = -((2*b)^2)*Q := by
  rw [div_pow,odd.neg_pow,pow_right_comm u,hu,shape,mul_pow P (u^q)]
  have eq : -y^q/(u^q)^2 * (η*(P^2*(u^q)^2)) = -(P^2)*(η*y^q) := by
    field_simp
  rw [eq,←factor]
  ring

variable [CharZero E]

theorem point {a b u : ℤ} {p e k : ℕ} {z β y : E} (odd : Odd q)
    (nz : z≠0) (plus : 1+z≠0) (ns : a+b≠0) (pos : 0<q)
    (sum : a+b=(p:ℤ)^e*u^q) (shape : 2*β=(p:E)^(e+k))
    (factor : (p:E)^(2*k)*(((a:E)+b)^2-(2-(z+z⁻¹))*((a:E)*b))=(4-(2-(z+z⁻¹)))*y^q) :
    (-y/(u:E)^2)^q = (β*normalized E z (a-b) (a+b))^2-β^2 := by
  have sn : (a:E)+(b:E) ≠ 0 := by exact_mod_cast ns
  have us : (a:E)+(b:E) = (p:E)^e*(u:E)^q := by exact_mod_cast sum
  have un : (u:E)≠0 := by
    intro hu
    apply sn
    rw [us,hu,zero_pow pos.ne',mul_zero]
  rw [pow_add] at shape
  rw [Nat.mul_comm 2 k,pow_mul] at factor
  apply mul_right_cancel₀ (mul_ne_zero (eta nz plus) (pow_ne_zero _ sn))
  rw [scaled odd un us shape factor,normalized,Int.cast_sub,Int.cast_add,
    conic sn (horizontal nz plus)]

#print axioms horizontal
#print axioms point

end
end Proofs.Beal.VariableOrbitProjectEquation
