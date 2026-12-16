module

public import Proofs.Beal.VariableOrbitRoomCubicVector
import Mathlib.Tactic

/-! # Transporting the reversed monic quotient across residue fields -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicTransport
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open Polynomial
open VariableOrbitRoomCubicProfile (e)
open VariableOrbitRoomCubicQuotient (quotient divisor monic)
open VariableOrbitRoomCubicVector (b)

variable {K L : Type*} [Field K] [Field L] (incl : K →+* L)

theorem map_e (l A B H : K) :
    (e l A B H).map incl = e (incl l) (incl A) (incl B) (incl H) := by
  simp [e,map_ofNat]

theorem map_quotient (g : ℕ) (l A B H : K) :
    (quotient g l A B H).map incl = quotient g (incl l) (incl A) (incl B) (incl H) := by
  rw [quotient,map_divByMonic incl (monic l),quotient]
  simp [map_e,divisor]

theorem map_b (g : ℕ) (l A B H : K) (i : ℕ) :
    incl (b g l A B H i) = b g (incl l) (incl A) (incl B) (incl H) i := by
  rw [b,b,map_neg,←coeff_map,map_quotient]

theorem first {g : ℕ} (pos : 0<g) (l A B H : K) :
    incl (b g l A B H 0) = 2 * incl H := by
  rw [map_b,VariableOrbitRoomCubicVector.first pos]

#print axioms map_quotient
#print axioms map_b
#print axioms first

end
end Proofs.Beal.VariableOrbitRoomCubicTransport
