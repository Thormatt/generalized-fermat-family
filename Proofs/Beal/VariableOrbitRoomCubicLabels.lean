module

public import Proofs.Beal.VariableOrbitRayWildAxis
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Eight cubic products on the four infinity coordinates -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicLabels
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open VariableOrbitRayWildAxis (ray)

/-- Each pair of rows fixes its first index and compares the smallest
other index with the two remaining choices. -/
def row : Fin 8 → Fin 4 × Fin 4 × Fin 4 :=
  ![(0,1,2), (0,1,3), (1,0,2), (1,0,3), (2,0,1), (2,0,3), (3,0,1), (3,0,2)]

def cubic {R : Type*} [CommRing R] (x : Fin 4 → R) (i : Fin 8) : R :=
  x (row i).1 * ((x (row i).2.1)^2 - (x (row i).2.2)^2)

theorem scale {R : Type*} [CommRing R] (x : Fin 4 → R) (c : R) (i : Fin 8) :
    cubic (fun j => c*x j) i = c^3 * cubic x i := by
  unfold cubic
  ring

variable {K : Type*} [Field K]

/-- For the four labels 1, 2, 3, 8, collect the opposite signs in the
sixteen signed half-sums using the convention r(x) = (1+x)/(1-x). -/
def L (w : K) : Fin 4 → K :=
  ![2*(ray w + ray (w^2) - ray (w^3) - 2*ray (w^4) - ray (w^5) + ray (w^6) + ray (w^7)),
    2*(ray w - ray (w^2) + ray (w^3) - 2*ray (w^4) + ray (w^5) - ray (w^6) + ray (w^7)),
    2*(ray w - ray (w^2) - ray (w^3) + 2*ray (w^4) - ray (w^5) - ray (w^6) + ray (w^7)),
    2*(-ray w + ray (w^2) + ray (w^3) - ray (w^5) - ray (w^6) + ray (w^7))]

theorem map {F : Type*} [Field F] (σ : K →+* F) (w : K) (i : Fin 4) :
    σ (L w i) = L (σ w) i := by
  fin_cases i <;> simp [L,VariableOrbitRayWildAxis.map_ray, map_ofNat]

#print axioms scale
#print axioms map

end
end Proofs.Beal.VariableOrbitRoomCubicLabels
