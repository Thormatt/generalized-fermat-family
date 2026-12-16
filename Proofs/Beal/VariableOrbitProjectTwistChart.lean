module

public import Proofs.Beal.VariableOrbitProjectScale
import Mathlib.Tactic

/-! # Scaling the translated cyclotomic curve by the branch ordinate -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectTwistChart
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial
open VariableOrbitProjectScale (uniformizer scaled)
open VariableOrbitProjectGeometric (curve)
open VariableOrbitProjectChart (Chart)
variable {k R : Type*} [Field k] [CommRing R] [IsDomain R]
    {g : ℕ} [hp : Fact (2*g+1).Prime] {ξ : R} {β d b : k}

/-- No integrality hypothesis on b or β enters the change of variables. -/
theorem chart (hξ : IsPrimitiveRoot ξ (2*g+1)) (ι : R →+* k) (hi : Function.Injective ι)
    (hβ : β^2=d) (ne : β≠0) (hb : b^(2*g+1) = -d) :
    Chart (2*g+1) d (b*ι (1-ξ)) (β*ι (1-ξ)^(g+1)) b (curve ι ξ g) := by
  have nz : b≠0 := by
    intro e
    rw [e,zero_pow (by omega : 2*g+1≠0),eq_neg_iff_add_eq_zero,zero_add,←hβ] at hb
    exact pow_ne_zero _ ne hb
  have hn := uniformizer hξ ι hi
  refine ⟨mul_ne_zero nz hn,mul_ne_zero ne (pow_ne_zero _ hn),?_⟩
  have x : C b + C (b*ι (1-ξ))*X=C b*(1+C (ι (1-ξ))*X) := by rw [C_mul];ring
  rw [←C_pow,mul_pow,hβ,←pow_mul,show (g+1)*2=2*g+2 by omega,C_mul,C_pow,
    mul_assoc,scaled hξ ι hi,x,mul_pow,←C_pow,hb,C_neg]
  ring

#print axioms chart

end
end Proofs.Beal.VariableOrbitProjectTwistChart
