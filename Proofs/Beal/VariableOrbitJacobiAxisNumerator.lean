module

public import Proofs.Beal.VariableOrbitJacobiAxisBlocks
import Mathlib.Tactic

/-! # A d-term integer numerator for all second primes in one residue class -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiAxisNumerator
open Finset
open VariableOrbitJacobiAxisPeriod (delta period)
open VariableOrbitJacobiAxisFold (score)
open VariableOrbitJacobiAxisBlocks (paired tail)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500

variable {p q d : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "P" => ZMod p
local notation "Q" => ZMod q

def piece (r i : ℕ) : ℤ := ((r-i:ℕ):ℤ)^2

def term (r : ℕ) (x : P) : ℤ :=
  (r:ℤ)^2*(((-x).val:ℤ)-x.val)+p*(piece r (-x).val-piece r x.val)

def numerator (d : ℕ) (a y : P) : ℤ :=
  ∑ j ∈ range d, term a.val (y/a^j)

theorem edge {N r : ℕ} (e : (N:Q)= -(r:Q)) (i : ℕ) :
    (tail N r i:Q)=(piece r i:Q) := by
  by_cases h : i<r
  · rw [tail,ite_eq_left h,piece,Int.cast_pow,Int.cast_add,Int.cast_natCast,
      Int.cast_natCast,Int.cast_pow,Int.cast_natCast,Nat.cast_sub h.le,e]
    ring
  · rw [tail,ite_eq_right h,piece,Nat.sub_eq_zero_of_le (not_lt.mp h)]
    simp

theorem compress {n r : ℕ} (decomp : n*p+r=q) (hr : r≤p) (x : P) :
    (p:Q)*(delta q x:Q)=(term r x:Q) := by
  have e : ((n*p:ℕ):Q)= -(r:Q) := by
    apply eq_neg_of_add_eq_zero_left
    rw [←Nat.cast_add,decomp,ZMod.natCast_self]
  have np : (n:Q)*p= -(r:Q) := by rw [←Nat.cast_mul,e]
  rw [←congrArg (fun i => (delta i x:Q)) decomp,paired n hr,term]
  simp only [Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_sub,
    edge e]
  rw [show (r:Q)^2=((n:Q)*p)^2 from by rw [np,neg_sq]]
  ring

theorem read_delta (x : P) : (p:Q)*(delta q x:Q)=(term (q:P).val x:Q) := by
  rw [ZMod.val_natCast]
  apply compress (n:=q/p) _ (Nat.mod_lt q hp.out.pos).le
  rw [Nat.mul_comm,Nat.div_add_mod]

theorem formula [NeZero d] (per : IsPrimitiveRoot (q:P) d) (y : P) :
    (p:Q)*score q d y=(numerator d (q:P) y:Q) := by
  simp only [period per,mul_sum,read_delta,numerator,Int.cast_sum]

#print axioms edge
#print axioms compress
#print axioms read_delta
#print axioms formula
end
end Proofs.Beal.VariableOrbitJacobiAxisNumerator
