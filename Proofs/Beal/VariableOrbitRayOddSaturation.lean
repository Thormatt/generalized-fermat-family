module

public import Proofs.Beal.VariableOrbitRayOddTable
import Mathlib.Tactic

/-! # Detecting a folded coefficient by a mixed product

Folding both factors unnecessarily multiplies the convolution by
a full period length. Retaining one unfolded factor allows degree
divisible by the coefficient characteristic.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayOddSaturation
open Finset MonoidAlgebra
open VariableOrbitRayOddPeriod (index)
open VariableOrbitRayOddTable (cycle read raised folded)
open VariableOrbitRayReduced (table)
open VariableOrbitRayOrbitSum (orbit phase traced)
open VariableOrbitRayFourier (oddPart)
open VariableOrbitRayObstruction (Relations centered)
open VariableOrbitRayOddConvolution (fourier at_single)
open VariableOrbitRayWildAxis (ray)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {p q d : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "P" => ZMod p
local notation "Q" => ZMod q

theorem saturated (ne : p≠q) (cop : q.Coprime (index p q)) (fixed : (q:P)^d=1)
    (f : P → Q) (zero : table f * (table f * cycle p q d)=0) (y : P) :
    ∑ j ∈ range d, f (y/(q:P)^j) = 0 := by
  have nil : table f ^ q * cycle p q d=0 := by
    calc
      _ = table f ^ ((q-2)+2) * cycle p q d := by rw [Nat.sub_add_cancel hq.out.two_le]
      _ = 0 := by rw [pow_add,sq,mul_assoc,mul_assoc,zero,mul_zero]
  rw [←read ne,←raised ne cop fixed,nil]
  rfl

variable {K : Type*} [Field K] [Algebra (ZMod q) K] {w : K}
local notation "ι" => algebraMap (ZMod q) K

theorem mixed (w : K) (b : P) (f g : P → Q) :
    fourier w b (table f * table g) =
      ∑ i : P, ι (f i) * ∑ j : P, ι (g j) * phase w ((b*i)*j) := by
  simp only [table,sum_mul,mul_sum,single_mul_single,map_sum,at_single,map_mul,mul_assoc]
  rw [sum_comm]

variable [Finite K]
local notation "D" => Module.finrank (ZMod q) K

theorem row (hw : IsPrimitiveRoot w p) (ne : p≠q) (f : P → Q) (b : P) :
    fourier w b (table f * table (orbit q D)) =
      -(p:K)*ι (∑ i : P, f i * traced q w (b*i)) := by
  rw [mixed]
  simp_rw [VariableOrbitRayOddGeneral.trace_row hw ne]
  simp only [map_sum,map_mul,mul_left_comm _ (-(p:K)),←mul_sum]

theorem product (hw : IsPrimitiveRoot w p) (ne : p≠q)
    (rel : Relations (fun i : P => traced q w i)) :
    table (oddPart q : P → Q) * table (orbit q D)=0 := by
  apply VariableOrbitRayOddReduced.injective hw ne
  intro b
  rw [row hw ne]
  by_cases nb : b=0
  · simp [nb,traced,phase,ray]
  rw [centered rel b nb,map_zero,mul_zero]

theorem vanish (hw : IsPrimitiveRoot w p) (ne : p≠q) (cop : q.Coprime (index p q))
    (rel : Relations (fun i : P => traced q w i)) :
    ∀ i : P, orbit q D i=0 := by
  have eq := product hw ne rel
  rw [folded ne] at eq
  exact saturated ne cop (VariableOrbitRayOddTrace.fixed hw) _ eq

#print axioms saturated
#print axioms mixed
#print axioms row
#print axioms product
#print axioms vanish
end
end Proofs.Beal.VariableOrbitRayOddSaturation
