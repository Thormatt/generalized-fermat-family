module

public import Proofs.Beal.VariableOrbitProjectZero
import Mathlib.Tactic

/-! # The full virtuality and inversion conditions form one subgroup -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankVirtual
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField IsDedekindDomain VariableCover VariableLocalization
open VariableExclusion (powerClass)
open VariableOrbitProjectZero (Virtual)
open scoped Classical
set_option maxHeartbeats 2300000
variable {q : ℕ} {E : Type*} [Field E] [NumberField E]

def signed (q : ℕ) (θ : E ≃+* E) : Subgroup (PowerClasses q E) where
  carrier := {c | Virtual q c ∧ powerMap q θ.toRingHom c=c⁻¹}
  one_mem' := by
    refine ⟨⟨1,map_one _,fun P => ?_⟩,by simp⟩
    simp
  mul_mem' := by
    rintro x y ⟨⟨u,rfl,a⟩,hx⟩ ⟨⟨v,rfl,b⟩,hy⟩
    refine ⟨⟨u*v,map_mul _ _ _,fun P => ?_⟩,by rw [map_mul,hx,hy];exact (mul_inv ..).symm⟩
    rw [Units.val_mul,map_mul,WithZero.log_mul
      ((P.valuation E).ne_zero_iff.mpr u.ne_zero) ((P.valuation E).ne_zero_iff.mpr v.ne_zero)]
    exact dvd_add (a P) (b P)
  inv_mem' := by
    rintro x ⟨⟨u,rfl,a⟩,hx⟩
    refine ⟨⟨u⁻¹,map_inv _ _,fun P => ?_⟩,by rw [map_inv,hx]⟩
    rw [Units.val_inv_eq_inv_val,map_inv₀,WithZero.log_inv]
    exact dvd_neg.mpr (a P)

theorem mem {θ : E ≃+* E} {c : PowerClasses q E} :
    c ∈ signed q θ ↔ Virtual q c ∧ powerMap q θ.toRingHom c=c⁻¹ := Iff.rfl

#print axioms signed

end
end Proofs.Beal.VariableOrbitRankVirtual
