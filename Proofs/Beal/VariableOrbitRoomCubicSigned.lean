module

public import Proofs.Beal.VariableOrbitRoomCubicDepth
public import Proofs.Beal.VariableOrbitRoomCubicSign
public import Proofs.Beal.VariableOrbitRoomCubicTransport
import Mathlib.Tactic

/-! # A signed four-pair mark with the vector taken in the small residue field -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicSigned
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open Polynomial VariableCusp
open VariableOrbitRoomCubicSign (pick)
open VariableOrbitRoomCubicVector (b)
open VariableOrbitRoomCubicDepth (moment)
open VariableOrbitRoomCubicJet (all4)
open VariableOrbitRoomCubicQuadratic (At swap)
open VariableOrbitRoomCubicShape (D)

variable {R K L : Type*} [CommRing R] [Field K] [Field L] {π : R →+* L} {incl : K →+* L}
    {q g m : ℕ} {l A : R} {l₀ A₀ B H a : K} {u t s : Fin 4 → R}

theorem marked {G : R[X]} (hg : 2*g+1=q) (pos : 0<g)
    (hπ : (q:L)=0) (surj : Function.Surjective π) (hm : 1≤m)
    (n3 : (3:L) ≠ 0)
    (at₀ : ∀ i, At π ((q:R)^m) l A (incl B) (incl H) (u i) (t i) (s i))
    (linear : u 0 + u 1 - u 2 - u 3 = 0)
    (third : π (u 0)^3 + π (u 1)^3 - π (u 2)^3 - π (u 3)^3 = incl a)
    (rl : π l = incl l₀) (rA : π A = incl A₀) :
    Marked π q G (D g (pick t s) (pick s t)) (2*g+8) (3*m)
      (-mark g (fun j => incl (a*b g l₀ A₀ B H j))) := by
  have pairs (i : Fin 4) : At π ((q:R)^m) l A (incl B) (incl H)
      (pick u (-u) i) (pick t s i) (pick s t i) := by
    fin_cases i
    · exact at₀ 0
    · exact at₀ 1
    · exact swap π (at₀ 2)
    · exact swap π (at₀ 3)
  have zero : all4 (pick u (-u)) = 0 := by
    simpa [all4,pick,sub_eq_add_neg] using linear
  have eq : moment π (pick u (-u)) = incl a := by
    rw [←third]
    simp [moment,all4,pick]
    ring
  have h := VariableOrbitRoomCubicDepth.marked π (G:=G) hg pos hπ surj n3 hm zero pairs
  rw [eq,rl,rA] at h
  simpa only [map_mul,VariableOrbitRoomCubicTransport.map_b] using h

#print axioms marked

end
end Proofs.Beal.VariableOrbitRoomCubicSigned
