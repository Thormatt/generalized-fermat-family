module

public import Proofs.Beal.VariableOrbitCompositeCheck
public import Proofs.Beal.VariableOrbitCompositeKill
import Mathlib.Tactic

/-! # A single finite verification for all complementary Jacobi weight pairs -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCompositeBatch
open VariableOrbitCompositeKill (Table)
open VariableOrbitCompositeCheck (withRows cached)
open VariableOrbitJacobiCheck (all one)
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 6500

/-- Vector number j is the inverse (or projected row) for weight 2j.
The outer list starts with the vector for weight 2. -/
def batch (p q d : ℕ) (L R : ℕ → ℕ → ℕ) : Bool :=
  all (fun j => withRows p q d (2*j) (L j) (R j)) ((q-2)/2)

/-- Each natural number packs one vector in base q. Its units digit
is ignored. Positions 1 through p−1 are the nonzero residues. -/
def unpack (q : ℕ) (A : List ℕ) (j i : ℕ) : ℕ :=
  (A.getD (j-1) 0 / q^i) % q

def passed (p q d : ℕ) (L R : List ℕ) : Bool :=
  batch p q d (unpack q L) (unpack q R)

/-- The explicit list format also ignores position zero in each vector. -/
def entry (A : List (List ℕ)) (j i : ℕ) : ℕ :=
  (A.getD (j-1) []).getD i 0

def listed (p q d : ℕ) (L R : List (List ℕ)) : Bool :=
  batch p q d (entry L) (entry R)

variable {p q d : ℕ} [Fact p.Prime] [Fact q.Prime] (h : p≠q)

theorem sound {L R : ℕ → ℕ → ℕ} (hd : d*p%q=1) (test : batch p q d L R) :
    Table h := by
  rintro t low high ⟨j,rfl⟩
  have e := one test (by omega : 0<j) (by omega : j≤(q-2)/2)
  rw [two_mul] at e
  exact ⟨L j,cached h hd high.le e⟩

theorem verify {L R : List ℕ} (hd : d*p%q=1) (test : passed p q d L R) : Table h :=
  sound h hd (L:=unpack q L) (R:=unpack q R) test

theorem explicit {L R : List (List ℕ)} (hd : d*p%q=1) (test : listed p q d L R) : Table h :=
  sound h hd (L:=entry L) (R:=entry R) test

#print axioms sound
#print axioms verify
#print axioms explicit
end
end Proofs.Beal.VariableOrbitCompositeBatch
