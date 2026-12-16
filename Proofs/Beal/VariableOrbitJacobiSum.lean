module

public import Proofs.Beal.VariableOrbitJacobiInterface
import Mathlib.Tactic

/-! # Reindex all lower-half translates with arbitrary weights -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiSum
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open NumberField VariableClassAction
open VariableOrbitRaySlopeCharacter (aut root)
variable {p q : ℕ} [hp : Fact p.Prime]
local notation "U" => (ZMod p)ˣ
open VariableOrbitJacobiInterface
variable {G : Type*} [CommGroup G]

theorem translate (f : U → G) (L : U → ℕ) :
    (∏ b : U, (∏ i ∈ half p, f (b*i⁻¹)) ^ L b) =
    ∏ j : U, f j ^ (∑ i ∈ half p, L (j*i)) := by
  simp_rw [←prod_pow_eq_pow_sum, ←prod_pow]
  rw [prod_comm,prod_comm (s:=univ) (t:=half p)]
  apply prod_congr rfl
  intro i _
  exact Fintype.prod_equiv (Equiv.mulRight i⁻¹)
    (fun b => f (b*i⁻¹)^L b) (fun j => f j^L (j*i))
    (fun b => by simp)

theorem combine (f : U → G) (kill : ∀ j, f j^q=1)
    (relations : ∀ b : U, ∏ i ∈ half p, f (b*i⁻¹)=1)
    (s : U) {L : ℕ → ℕ} (test : Certificate q s L) :
    f 1*f (-s)=f s*f (-1) := by
  classical
  have e := (translate f (fun b => L (b:ZMod p).val)).symm
  simp only [relations,one_pow,prod_const_one] at e
  have eq := congrArg (fun a : U → G => ∏ j, a j) (funext (fun j =>
    pow_eq_pow_of_modEq (test j) (kill j)))
  have pite (x : G) (P : Prop) [Decidable P] :
      x^(if P then (1:ℕ) else 0) = if P then x else 1 := by split <;> simp
  simp only [pow_add,prod_mul_distrib,e,one_mul,pite,prod_ite_eq',mem_univ,ite_true] at eq
  exact eq

#print axioms translate
#print axioms combine

end
end Proofs.Beal.VariableOrbitJacobiSum
