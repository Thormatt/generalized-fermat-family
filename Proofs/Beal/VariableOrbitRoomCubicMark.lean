module

public import Proofs.Beal.VariableOrbitRoomCubicCorrection
import Mathlib.Tactic

/-! # The negative mark of a cubic orbit product -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicMark
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open Polynomial VariableCusp
open VariableOrbitRoomCubicProfile (e)
open VariableOrbitRoomCubicQuotient (rem quotient divisor short)
open VariableOrbitRoomCubicVector (b formula)

variable {K R : Type*} [Field K] [CommRing R] {π : R →+* K} {q g m : ℕ}

/-- Substitute the square variable in the monic division. -/
theorem identity (g : ℕ) (t A B H : K) :
    X^(2*g) * (e t A B H).comp (X^2) - (rem g t A B H).comp (X^2) =
      (X^2-C (t^2))^4 * (quotient g t A B H).comp (X^2) := by
  have h := congrArg (fun f : K[X] => f.comp (X^2))
    (VariableOrbitRoomCubicQuotient.split g t A B H)
  simp only [add_comp,mul_comp,divisor,pow_comp,sub_comp,X_comp,C_comp,←pow_mul] at h
  rw [← h,add_sub_cancel_left]

/-- The input depth m can be three times the original pair depth.
Only the residue error and the even lift P are required. -/
theorem marked {G D P E : R[X]} {t A B H Z : K}
    (hg : 2*g+1=q) (pos : 0<g) (hπ : (q:K)=0) (surj : Function.Surjective π)
    (hm : 1≤m) (hp : Shape q (2*g+8) P 0) (hd : D=P+(q:R[X])^m*E)
    (rd : red π D=X^(2*g)*(X^2-C (t^2))^4)
    (re : red π E=C Z*X^(2*g+1)*(e t A B H).comp (X^2)) :
    Marked π q G D (2*g+8) m (-mark g (fun i => Z*b g t A B H i)) := by
  obtain ⟨F,hF,rF⟩ := VariableOrbitRoomCubicCorrection.lift hg surj Z (short g t A B H)
  intro S hs
  refine adjust (E:=E) (U:=0) hπ hm hs hp (by simpa using hd) hF ?_
  rw [map_zero,mul_zero,add_zero,sub_zero,re,rd,rF,formula pos]
  have ord : (X:K[X])^(q-2)*X = X^(2*g) := by rw [←pow_succ,show q-2+1=2*g by omega]
  have collect (f r : K[X]) :
      X^(q-2)*(C Z*X^(2*g+1)*f - C Z*X*r) =
        X^(2*g)*C Z*(X^(2*g)*f-r) := by
    rw [pow_succ (X:K[X]) (2*g),
      show C Z*(X^(2*g)*X)*f-C Z*X*r = X*(C Z*(X^(2*g)*f-r)) by ring,
      ←mul_assoc,ord]
    ring
  rw [collect,identity]
  ring

#print axioms identity
#print axioms marked

end
end Proofs.Beal.VariableOrbitRoomCubicMark
