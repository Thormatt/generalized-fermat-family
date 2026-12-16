module

public import Proofs.Beal.VariableOrbitRoomCubicProduct
import Mathlib.Tactic

/-! # An even shape through order two for the padded eight-point product -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicShape
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial VariableCusp VariableOrbitRoomCubicJet VariableOrbitRoomCubicProduct
variable {R : Type*} [CommRing R]

def D (g : ℕ) (t s : Fin 4 → R) : R[X] :=
  X^(2*g)*(((X-C (t 0))*(X+C (s 0)))*((X-C (t 1))*(X+C (s 1)))*
    ((X-C (t 2))*(X+C (s 2)))*((X-C (t 3))*(X+C (s 3))))

def P (g : ℕ) (l d A : R) (u b : Fin 4 → R) :=
  X^(2*g)*(base l^4+C d^2*two (base l) (slope A u) (consts b))

theorem shape (q g : ℕ) (l d A : R) (u b : Fin 4 → R) :
    Shape q (2*g+8) (P g l d A u b) 0 := by
  have h : Fits 2 0 (base l) := by
    rw [base,sub_eq_add_neg,← map_neg]
    exact (fits_pow 2).add ((fits_const _).enlarge (by decide) (by decide))
  have a (i : Fin 4) : Fits 1 0 (slope A u i) := by
    simpa only [VariableOrbitRoomCubicProduct.slope,pow_one] using (fits_pow 1).scale (-2*A*u i)
  have c (i : Fin 4) : Fits 0 0 (consts b i) := fits_const _
  have c' : Fits 0 0 (all4 (consts b)) := (((c 0).add (c 1)).add (c 2)).add (c 3)
  have v : Fits 6 0 (two (base l) (slope A u) (consts b)) := by
    unfold two
    refine ((h.pow 3).mul c').add ((h.pow 2).mul ?_)
    exact ((((((a 0).mul (a 1)).add ((a 0).mul (a 2))).add ((a 0).mul (a 3))).add
      ((a 1).mul (a 2))).add ((a 1).mul (a 3))).add ((a 2).mul (a 3))
  have e : Fits 8 0 (base l^4+C d^2*two (base l) (slope A u) (consts b)) := by
    rw [← map_pow]
    exact (h.pow 4).add ((v.scale _).enlarge (by decide) (by decide))
  exact ⟨(fits_pow (2*g)).mul e,fits_zero _ _⟩

#print axioms shape

end
end Proofs.Beal.VariableOrbitRoomCubicShape
