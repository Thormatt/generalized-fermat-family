module

public import Proofs.Beal.VariableOrbitRoomCubicLabels
public import Proofs.Beal.VariableOrbitRankInfinityDistinct
import Mathlib.Tactic

/-! # Orientations of the four infinity coordinates -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicOrient
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open VariableOrbitRoomCubicLabels (row)
open VariableOrbitRankProduct (R r)

def base : Fin 4 → ℤ := ![1,2,3,8]

/-- Fourth coordinate after the three indices of a cubic row. -/
def fourth : Fin 8 → Fin 4 := ![3,2,3,2,3,1,2,1]

/-- Each row uses the pairs (i,j), (i,k), with the two remaining
indices in increasing order. The sign is applied to the second and
fourth coordinates together. -/
def partner (i : Fin 8) (e : Fin 4) : Fin 4 :=
  if e.val < 2 then (row i).2.1 else (row i).2.2

def rest (i : Fin 8) (e : Fin 4) : Fin 4 :=
  if e.val < 2 then (row i).2.2 else (row i).2.1

def sign : Fin 4 → ℤ := ![1,-1,1,-1]

def x (i : Fin 8) (e : Fin 4) : ℤ := base (row i).1 + sign e * base (partner i e)
def j (i : Fin 8) (e : Fin 4) : ℤ := base (rest i e) + sign e * base (fourth i)
def k (i : Fin 8) (e : Fin 4) : ℤ := base (rest i e) - sign e * base (fourth i)
def l (i : Fin 8) (e : Fin 4) : ℤ := base (row i).1 - sign e * base (partner i e)

variable {F G : Type*} [Field F] [Field G]

/-- The ordinary exponents use w as root, so the ray coordinates use w². -/
def X (i : Fin 8) (e : Fin 4) (w : F) := w ^ x i e
def J (i : Fin 8) (e : Fin 4) (w : F) := w ^ j i e
def K (i : Fin 8) (e : Fin 4) (w : F) := w ^ k i e
def L (i : Fin 8) (e : Fin 4) (w : F) := w ^ l i e

def V (i : Fin 8) (e : Fin 4) (w : F) : F :=
  R (X i e w) (J i e w) - R (X i e w) (K i e w)

def C (w : F) : F :=
  let z := w^2
  (1+z+z^2+z^3+z^4+z^5+z^6)/(z*(1+z^4))

variable (φ : F →+* G) (i : Fin 8) (e : Fin 4) (w : F)

theorem map_X : φ (X i e w) = X i e (φ w) := map_zpow₀ φ w _
theorem map_J : φ (J i e w) = J i e (φ w) := map_zpow₀ φ w _
theorem map_K : φ (K i e w) = K i e (φ w) := map_zpow₀ φ w _
theorem map_L : φ (L i e w) = L i e (φ w) := map_zpow₀ φ w _

theorem map_C : φ (C w) = C (φ w) := by simp [C]

theorem map_V : φ (V i e w) = V i e (φ w) := by
  simp [V,R,r,map_X,map_J,map_K]

#print axioms map_X
#print axioms map_C
#print axioms map_V

end
end Proofs.Beal.VariableOrbitRoomCubicOrient
