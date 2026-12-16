module

public import Proofs.Beal.VariableOrbitOddMomentFloor
import Mathlib.Tactic

/-! # Arithmetic for a two-level cut of the quotient digit -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentGrid
open Finset
noncomputable section

def V (q : ℕ) (P : ℕ → ZMod q) (u n : ℕ) :=
  ∑ t ∈ range (n%(q-1)), P ((q*t+u)%(q*(q-1)))

def v (q : ℕ) (up : Bool) (A u x : ℕ) :=
  if up then ((u+1)*A+(q-1)-x%(q-1))%(q-1)
  else (x+1+(q-1)-(u*A)%(q-1))%(q-1)

def term (q : ℕ) (P : ℕ → ZMod q) (up : Bool) (A u x : ℕ) :=
  let u' := if up then u+1 else u+q*(q-1)-1
  V q P u' A + V q P u (v q up A u x) - V q P u' (v q up A u x)

def offset (q : ℕ) (add : Bool) (a m j b : ℕ) :=
  if add then (a*b+j)/m else (a*b+m*(q-1)-(j+1))/m

def edge (q H h : ℕ) := (h*H+q-1)/q

def tower (q : ℕ) (P : ℕ → ZMod q) (up add : Bool) (A H a m : ℕ) :=
  ∑ h ∈ range (q*m), ∑ b ∈ Ico (edge q H h) (edge q H (h+1)),
    term q P up A (h/m) (offset q add a m (h/q) b)

def block (q : ℕ) (P : ℕ → ZMod q) (up add : Bool) (A a m : ℕ) :=
  ∑ h ∈ range (q*m), ∑ b ∈ range (m*(q-1)),
    term q P up A (h/m) (offset q add a m (h/q) b)

end
end Proofs.Beal.VariableOrbitOddMomentGrid
