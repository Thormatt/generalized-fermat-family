module

public import Proofs.Beal.VariableOrbitRoomRationalSection
public import Proofs.Beal.VariableOrbitRoomRationalValue
import Mathlib.Tactic

/-! # Counting rational congruences by integer sums over prime-field characters -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomRationalCount
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open VariableWitt
variable {N q : ℕ} [Fact q.Prime] {K : Type*} [Field K] [CharP K q] [Finite K]
local notation "D" => DirichletCharacter (W q K) N
local notation "U" => (ZMod N)ˣ

open Finset
open scoped Classical
open VariableOrbitRoomRationalField (Rational)
open VariableOrbitRoomRationalSection (up realizes rational injective onto)
open VariableOrbitRoomRationalValue (integer level)
open VariableOrbitRoomSplitProduct (eig)
set_option synthInstance.maxHeartbeats 200000
variable [NeZero N]

scoped instance chars : Fintype (U →* (ZMod q)ˣ) :=
  Fintype.ofInjective (fun ψ => (ψ : U → (ZMod q)ˣ)) DFunLike.coe_injective

/-- The count uses only prime-field characters and integer arithmetic. -/
def layer (q : ℕ) [Fact q.Prime] (t : U → ℤ) (r : ℕ) : ℕ :=
  (univ.filter fun ψ : U →* (ZMod q)ˣ => (q:ℤ)^r ∣ integer (r-1) t ψ).card

theorem count (K : Type*) [Field K] [CharP K q] [Finite K]
    (good : ¬q ∣ N.totient) (t : U → ℤ) (r : ℕ) :
    #{χ : DirichletCharacter (W q K) N | (q:W q K)^r ∣ eig t χ ∧ Rational χ} =
      layer q t r := by
  symm
  unfold layer
  refine card_bij (fun ψ _ => up K ψ) ?_ ?_ ?_
  · intro ψ h
    exact mem_filter.mpr ⟨mem_univ _,(level good t _ ψ (realizes K ψ) r).mpr
      (mem_filter.mp h).2,rational K ψ⟩
  · intro ψ _ ψ' _ eq
    exact injective K eq
  · intro χ h
    obtain ⟨dv,rat⟩ := (mem_filter.mp h).2
    obtain ⟨ψ,rfl⟩ := onto good χ rat
    exact ⟨ψ,mem_filter.mpr ⟨mem_univ _,(level good t _ ψ (realizes K ψ) r).mp dv⟩,rfl⟩

theorem sum (K : Type*) [Field K] [CharP K q] [Finite K]
    (good : ¬q ∣ N.totient) (t : U → ℤ) (n : ℕ) :
    (∑ i ∈ range n,
      #{χ : DirichletCharacter (W q K) N | (q:W q K)^(i+1) ∣ eig t χ ∧ Rational χ}) =
      ∑ i ∈ range n, layer q t (i+1) :=
  sum_congr rfl fun i _ => count K good t (i+1)

#print axioms count
#print axioms sum

end
end Proofs.Beal.VariableOrbitRoomRationalCount
