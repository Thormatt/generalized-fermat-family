module

public import Proofs.Beal.VariableOrbitRayOneLift
import Mathlib.Tactic

/-! # Comparing the two exponents in the action on a Kummer radical -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayOneCross

open NumberField Polynomial VariableCover VariableLocalization
open VariableOrbitMotionSign (rad)
open VariableExclusion (powerClass)
open VariableOrbitRayOneRadical (root)
noncomputable section
set_option maxHeartbeats 1100000

variable {q : ℕ} [Fact q.Prime] {E : Type*} [Field E] {x : Eˣ} {ξ : E}
    (L : Type*) [Field L] [NumberField L] [Algebra E L] [IsSplittingField E L (rad q x)]
    (hξ : IsPrimitiveRoot ξ q) (nx : powerClass q x ≠ 1)
    (σ : E ≃+* E) {r s : ℕ} (hs : σ ξ = ξ ^ s)
    (eig : powerMap q σ.toRingHom (powerClass q x) = powerClass q x ^ r)

include hξ nx hs eig

/-- If the Kummer class and the root of unity transform with exponents r
and s, crossing a relative automorphism past the lift exchanges powers n
and l whenever s n and r l agree modulo q. -/
theorem all : ∃ ρ : L ≃+* L, (∀ b, ρ (algebraMap E L b) = algebraMap E L (σ b)) ∧
    ∀ n l : ℕ, r*l ≡ s*n [MOD q] → ∀ (τ : Gal(L/E)) z, ρ ((τ^n) z) = (τ^l) (ρ z) := by
  obtain ⟨ρ,base,d,atRoot⟩ := VariableOrbitRayOneLift.lift L hξ nx σ eig
  refine ⟨ρ,base,?_⟩
  intro n l pair τ z
  have hz : z ∈ Algebra.adjoin E {root q x L} := by
    rw [VariableOrbitRayOneRadical.adjoin L hξ nx]
    exact Algebra.mem_top
  induction hz using Algebra.adjoin_induction with
  | algebraMap a => rw [AlgEquiv.commutes,base,AlgEquiv.commutes]
  | add a b _ _ ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | mul a b _ _ ha hb => rw [map_mul,map_mul,ha,hb,map_mul,map_mul]
  | mem a ha =>
    rw [show a = root q x L from Set.mem_singleton_iff.mp ha]
    obtain ⟨j,power⟩ := VariableOrbitRayOneRadical.power (x:=x) L hξ τ
    let w := algebraMap E L ξ
    have wq : w^q = 1 := (hξ.map_of_injective (algebraMap E L).injective).pow_eq_one
    have key : ((w^j)^l)^r = ((w^s)^j)^n := by
      rw [←pow_mul,mul_comm l,pow_right_comm w j,pow_eq_pow_of_modEq pair wq,
        pow_mul,pow_right_comm (w^s) n j]
    rw [power,map_mul,map_pow,map_pow,base,hs,map_pow,atRoot,map_mul,
      map_pow,power,AlgEquiv.commutes,mul_pow,key,mul_assoc]

theorem cross : ∃ ρ : L ≃+* L, (∀ b, ρ (algebraMap E L b) = algebraMap E L (σ b)) ∧
    ∀ (τ : Gal(L/E)) z, ρ ((τ^r) z) = (τ^s) (ρ z) := by
  obtain ⟨ρ,base,h⟩ := all L hξ nx σ hs eig
  exact ⟨ρ,base,h r s (by rw [Nat.mul_comm])⟩

#print axioms all
#print axioms cross

end
end Proofs.Beal.VariableOrbitRayOneCross
