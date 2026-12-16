module

public import Proofs.Beal.VariableOrbitCMPrimitive
public import Proofs.Beal.VariableOrbitCMLocalProduct
import Mathlib.Tactic

/-! # The local identity for an arbitrary set of quotient characters -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMFiltered
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset DirichletCharacter
open VariableOrbitZeta (Character)
open scoped Classical
variable {N : ℕ} [NeZero N]
local notation "U" => (ZMod N)ˣ
variable (H : Subgroup (ZMod N)ˣ)
set_option maxHeartbeats 1800000

open VariableOrbitCMFourier (characters)

theorem criterion (χ : Character N) :
    χ ∈ characters H ↔ H ≤ χ.toUnitHom.ker := by
  rw [VariableOrbitCMFourier.mem]
  constructor
  · intro h u hu
    exact Units.ext (h u hu)
  intro h u hu
  exact congrArg Units.val (show χ.toUnitHom u=1 from h hu)

theorem join (I : Subgroup (ZMod N)ˣ) :
    characters (H ⊔ I) = (characters H).filter (· ∈ characters I) := by
  ext
  rw [mem_filter,criterion,criterion,criterion,sup_le_iff]

theorem local_factor {p m : ℕ} (dv : m∣N)
    (split : N=m ∨ N=p*m) (cop : p.Coprime m)
    (b : U) (red : (ZMod.unitsMap dv b : ZMod m)=p)
    {f g : ℕ} (pos : 0<f)
    (per : ∀ k : ℕ, b^k ∈ H ⊔ (ZMod.unitsMap dv).ker ↔ f∣k)
    (size : (characters (H ⊔ (ZMod.unitsMap dv).ker)).card = f*g) (T : ℂ) :
    (∏ χ ∈ characters H, (1-χ.primitiveCharacter (p:ZMod χ.conductor)*T)) =
      (1-T^f)^g := by
  rw [←VariableOrbitCMLocalProduct.product _ pos per size T,join,prod_filter]
  refine prod_congr rfl ?_
  intro χ _
  split_ifs with e
  · rw [VariableOrbitCMPrimitive.value dv cop b red e]
  rw [VariableOrbitCMPrimitive.zero dv split e,zero_mul,sub_zero]

#print axioms criterion
#print axioms join
#print axioms local_factor

end
end Proofs.Beal.VariableOrbitCMFiltered
