module

public import Proofs.Beal.VariableOrbitRoomIdeal
public import Proofs.Beal.VariableOrbitJacobiVirtual
import Mathlib.Tactic

/-! # From finite Jacobi correlation and support data to a virtual integral polynomial -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomJacobi
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial NumberField
open VariableOrbitUnits (E O gen generator)
open VariableOrbitJacobi (A J)
open VariableOrbitProjectZero (Virtual)
open VariableExclusion (powerClass)
open scoped VariableOrbitUnits
set_option maxHeartbeats 2900000
set_option maxRecDepth 8000

variable {N ℓ q : ℕ} [NeZero N]

def poly (coeff weight : ZMod N → ℕ) : ℤ[X] :=
  ∏ i : ZMod N, J coeff (X^i.val : ℤ[X]) ^ weight i

theorem eval {R : Type*} [CommRing R] (coeff weight : ZMod N → ℕ) (x : R) :
    aeval x (poly coeff weight) = ∏ i : ZMod N, J coeff (x^i.val) ^ weight i := by
  simp only [poly,_root_.map_prod,_root_.map_pow,VariableOrbitJacobi.map_J,aeval_X]

theorem evaluate (coeff weight : ZMod N → ℕ) :
    aeval (generator N) (poly coeff weight) = (A coeff weight : E N) := by
  refine (eval coeff weight (generator N)).trans ?_
  change _ = (algebraMap (O N) (E N)) (∏ i : ZMod N, J coeff (gen N ^ i.val) ^ weight i)
  simp only [_root_.map_prod,_root_.map_pow,VariableOrbitJacobi.map_J]
  rfl

/-- All checks in the table are finite and independent of any class group computation. -/
structure Table (N q ℓ : ℕ) [NeZero N] [Fact ℓ.Prime] where
  coeff : ZMod N → ℕ
  weight : ZMod N → ℕ
  support : ZMod N → Bool
  offset : ℕ
  root : ZMod ℓ
  large : 2<N
  prim : IsPrimitiveRoot root N
  tame : (N:ZMod ℓ) ≠ 0
  correlation : ∀ d : ZMod N,
    (∑ i : ZMod N, coeff (d+i) * coeff i) = offset + if d = 0 then ℓ else 0
  cop : ∀ i, weight i ≠ 0 → i.val.Coprime N
  lookup : ∀ a : ZMod N, a.val.Coprime N → (J coeff (root^a.val) = 0 ↔ support a = true)
  opposite : ∀ i : ZMod N, i.val.Coprime N →
    (-i).val.Coprime N ∧ (support i = true → ¬ support (-i) = true)
  rows : ∀ a : ZMod N, a.val.Coprime N →
    q ∣ ∑ i : ZMod N, if support (a*i) = true then weight i else 0

variable [hl : Fact ℓ.Prime] [Fact q.Prime] (t : Table N q ℓ)

def Table.F := poly t.coeff t.weight

theorem witness :
    ∃ u : (E N)ˣ, (u:E N) = aeval (generator N) t.F ∧ Virtual q (powerClass q u) := by
  let _ := IsCyclotomicExtension.Rat.isCMField (E N) (S:={N}) ⟨N,rfl,t.large⟩
  have nz := VariableOrbitJacobi.nonzero t.coeff t.weight (by have := t.large;omega)
    t.correlation t.cop hl.out.ne_zero
  obtain ⟨I,eq⟩ := VariableOrbitJacobiVirtual.ideal_power t.coeff t.weight
    (fun a => t.support a = true) (by have := t.large; omega) t.correlation t.cop
    t.prim t.tame t.lookup t.opposite t.rows
  exact ⟨VariableOrbitRoomIdeal.unit _ nz,(evaluate t.coeff t.weight).symm,
    VariableOrbitRoomIdeal.virtual nz eq⟩

#print axioms eval
#print axioms evaluate
#print axioms witness

end
end Proofs.Beal.VariableOrbitRoomJacobi
