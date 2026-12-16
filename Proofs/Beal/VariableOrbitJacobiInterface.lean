module

public import Proofs.Beal.VariableOrbitRaySlopeCharacter
import Mathlib.Tactic

/-! # The Jacobi relation needed on the support of a particular solution -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiInterface
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open NumberField VariableClassAction
open VariableOrbitRaySlopeCharacter (aut root)
variable {p q : ℕ} [hp : Fact p.Prime]
local notation "U" => (ZMod p)ˣ

def half (p : ℕ) [Fact p.Prime] : Finset (ZMod p)ˣ :=
  univ.filter fun i : (ZMod p)ˣ => 2*(i:ZMod p).val < p

theorem mem (i : U) : i ∈ half p ↔ 2*(i:ZMod p).val < p := by simp [half]

variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

def halfProduct (p : ℕ) [Fact p.Prime] [IsCyclotomicExtension {p} ℚ K] :
    ClassGroup (𝓞 K) →* ClassGroup (𝓞 K) where
  toFun c := ∏ i ∈ half p, action K (aut K i⁻¹) c
  map_one' := by simp
  map_mul' := by intro x y; simp only [map_mul,prod_mul_distrib]

/-- A certificate uses natural weights on indices modulo p.
Sums at all translates except ±1 and ±s cancel modulo q. -/
def Certificate (q : ℕ) (s : U) (L : ℕ → ℕ) : Prop :=
  ∀ j : U, ((∑ i ∈ half p, L ((j*i:U):ZMod p).val) + (if j=1 then 1 else 0) +
    (if j= -s then 1 else 0)) ≡
    ((if j=s then 1 else 0) + (if j= -1 then 1 else 0)) [MOD q]

#print axioms mem
#print axioms halfProduct

end
end Proofs.Beal.VariableOrbitJacobiInterface
