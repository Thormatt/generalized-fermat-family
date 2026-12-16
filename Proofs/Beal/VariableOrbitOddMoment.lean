module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Units
import Mathlib.Tactic

/-! # Read the normalized quotient digit at all primitive roots -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMoment
open Finset
noncomputable section

variable {q : ℕ} [Fact q.Prime]

def carry (q : ℕ) [Fact q.Prime] (l d : ZMod q) (i : ℕ) : ZMod q :=
  if i=q then -d else -(l^i)/(i:ZMod q)

def ZeroDigit (l d : ZMod q) : Prop :=
  d=0 ∧ (l=0 ∨ l=1 ∨ l= -1)

variable {R : Type*} [Field R] [Algebra (ZMod q) R]

def part (l d : ZMod q) (t : R) : R :=
  (∑ i ∈ Ico 1 (q+1), algebraMap (ZMod q) R (carry q l d i)*t^i) /
    (1-algebraMap (ZMod q) R l*t^q)

def digit (l d : ZMod q) (t : R) : R :=
  part l d t - part l d t⁻¹

def poly (p : ℕ) (F : ℕ → ZMod q) (t : R) : R :=
  ∑ n ∈ Ico 1 p, algebraMap (ZMod q) R (F n)*t^n

variable (R) in
def Reads (p : ℕ) (l d : ZMod q) (F : ℕ → ZMod q) : Prop :=
  ∀ t : R, IsPrimitiveRoot t p → poly p F t = digit l d t

variable (R) in
def Power (p : ℕ) [Fact p.Prime] (F : ℕ → ZMod q) : Prop :=
  ∀ w : R, IsPrimitiveRoot w p →
    ∑ i : (ZMod p)ˣ, ((i:ZMod p).val:R) * poly p F (w^((↑i⁻¹:ZMod p).val)) = 0

end
end Proofs.Beal.VariableOrbitOddMoment
