module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! # Reversing the last two pairs -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicSign
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

variable {G : Type*} [CommGroup G] {R : Type*}

def posNeg (f : Fin 4 → G) : G := f 0*f 1/(f 2*f 3)

def pick (t s : Fin 4 → R) : Fin 4 → R := ![t 0,t 1,s 2,s 3]

theorem product (f : R → G) (t s : Fin 4 → R) :
    (∏ i, f (pick t s i) / f (pick s t i)) = posNeg (fun i => f (t i) / f (s i)) := by
  simp [Fin.prod_univ_succ,pick,posNeg,div_eq_mul_inv,mul_comm,mul_assoc,mul_left_comm]

theorem map_posNeg {H : Type*} [CommGroup H] (φ : G →* H) (f : Fin 4 → G) :
    φ (posNeg f) = posNeg (fun i => φ (f i)) := by
  simp [posNeg]

#print axioms product
#print axioms map_posNeg

end
end Proofs.Beal.VariableOrbitRoomCubicSign
