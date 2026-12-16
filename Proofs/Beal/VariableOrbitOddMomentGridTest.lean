module

public import Proofs.Beal.VariableOrbitOddMomentGridNat
public import Proofs.Beal.VariableOrbitOddMomentFinite
import Mathlib.Tactic

/-! # A finite certificate for the ordinary grid -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentGridTest
open VariableOrbitOddMomentGridNat VariableOrbitOddMomentFinite
open VariableOrbitOddMomentCarry VariableOrbitOddMomentNatural

def conductor (q : ℕ) (up add : Bool) :=
  if up then (if add then 1 else span q+1-2*q)
  else (if add then 2*q-1 else span q-1)

def quotient (q : ℕ) (up add : Bool) :=
  if up then (if add then 0 else q-3)
  else (if add then 2 else 0)

def width (q : ℕ) := if q=5 then 6 else 2

def pool (q : ℕ) : List (ℕ × ℕ) :=
  if q=5 then [(1,1),(2,1),(1,2),(1,3)]
  else [(1,1),(2,1),(3,1),(3,2)]

def tryCut (q : ℕ) (up add : Bool) (T : ℕ → ℕ) (H a : ℕ) (x : ℕ × ℕ) : Bool :=
  let r := x.1
  let m := x.2
  let A := quotient q up add
  let H' := (H/r)%(q*m*(q-1))
  let a' := (a*r)%(m*(q-1))
  sumBand q T up add A H' a' m != 0 &&
  sumBox q T up add A a' m == 0

def grid (q : ℕ) (up add : Bool) (T : ℕ → ℕ) : Bool :=
  all (fun i =>
    let H := (q-1)*i
    H%q == 0 || (q == 5 && H%3 == 0) ||
    all (fun a => Nat.gcd (q-1) a != 1 ||
      (pool q).any (tryCut q up add T H a)) (width q*(q-1))) (q*6)

def test (q : ℕ) (up add : Bool) (l d : ℕ) : Bool :=
  let u := conductor q up add
  let T := traceAt q u l d
  all (fun i => column q T i (q-1) == 0) q &&
  (add || (T (span q-1) == 0 && T (u-1) == T u)) &&
  grid q up add T

def batch (q : ℕ) (up add : Bool) : Bool :=
  all (fun i => all (test q up add (i+2)) (if up && add then q else 1)) (q-3)

end Proofs.Beal.VariableOrbitOddMomentGridTest
