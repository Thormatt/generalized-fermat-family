module

public import Proofs.Beal.VariableOrbitRoomCubicCusp
public import Proofs.Beal.VariableMarks
import Mathlib.Tactic

/-! # Exact quadratic factors of a paired cusp expansion -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicQuadratic
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial VariableCusp VariableOrbitRoomCubicPair
variable {R K : Type*} [CommRing R] [Field K] (π : R →+* K)
    {d l A u t t' : R} {B H : K}

def At (d l A : R) (B H : K) (u t t' : R) : Prop :=
  Pair π d l (A*u) (B*(π u)^2) (H*(π u)^3) t t'

theorem swap (h : At π d l A B H u t t') : At π d l A B H (-u) t' t := by
  unfold At at *
  convert flip π h using 1 <;> simp
  ring

theorem factor (hd : π d = 0) (h : At π d l A B H u t t') :
    ∃ b c : R, π b = ((π A)^2-2*π l*B)*(π u)^2 ∧ π c = -2*H*(π u)^3 ∧
      (X-C t)*(X+C t') = (X^2-C (l^2)) +
        C d*(C (-2*A*u)*X) + C d^2*C b + C d^3*(C c*X) := by
  obtain ⟨v,w,z,rv,rw',rz,rfl,rfl⟩ := h
  let b := (A*u)^2-2*l*v-d*(l*(w+z)+d*(A*u*(z-w)+v^2+d*v*(w+z)+d^2*w*z))
  refine ⟨b,z-w,?_,?_,?_⟩
  · simp [b,hd,rv,map_ofNat]
    ring
  · rw [map_sub,rz,rw'];ring
  · simp only [b,map_add,map_mul,map_sub,map_pow,map_neg,map_ofNat]
    ring

#print axioms swap
#print axioms factor

end
end Proofs.Beal.VariableOrbitRoomCubicQuadratic
