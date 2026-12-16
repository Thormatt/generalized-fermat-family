module

public import Proofs.Beal.VariableOrbitProjectChain
import Mathlib.Tactic

/-! # Tame weights for arbitrary powers of a rotation difference on negative classes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectWeight
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableSplitThirdChain (D D_apply)
open VariableOrbitProjectKernel (Cyclic norm commute compatible telescope)
open VariableOrbitProjectChain (norm_commute)
variable {J H : Type*} [CommGroup J] [CommGroup H] {ρ j σ : J →* J} {q b : ℕ}

theorem action (conj : Function.Semiconj σ ρ ρ^[b]) (x : J) :
    D ρ (norm ρ b (σ x)) = σ (D ρ x) := by
  rw [D_apply,compatible (Function.Commute.refl (ρ : J → J)) b (σ x),←map_div,
    telescope,D_apply,map_div,conj x]

theorem iterate (conj : Function.Semiconj σ ρ ρ^[b]) (i : ℕ) (x : J) :
    (D ρ)^[i] ((norm ρ b)^[i] (σ x)) = σ ((D ρ)^[i] x) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply (norm ρ b : J → J),
      (compatible (commute (Function.Commute.refl (ρ : J → J))) b).iterate_right i,
      action conj,ih,Function.iterate_succ_apply]

theorem lift (c : Cyclic q 2 ρ j) (conj : Function.Semiconj σ ρ ρ^[b])
    (cm : Function.Commute σ j) {x : J} {i : ℕ} (neg : norm j 2 x=1)
    (fix : σ ((D ρ)^[i] x)=(D ρ)^[i] x) : (norm ρ b)^[i] (σ x)=x := by
  apply c.powers i _ neg ((iterate conj i x).trans fix)
  rw [(norm_commute c.comm.symm 2 b).iterate_right i (σ x),
    (compatible cm 2).symm x,neg,map_one]
  exact Function.iterate_fixed (map_one (norm ρ b)) i

variable {χ : J →* H}

theorem eval_norm (inv : ∀ x, χ (ρ x)=χ x) (b : ℕ) (x : J) :
    χ (norm ρ b x) = χ x ^ b := by
  induction b generalizing x with
  | zero => simp
  | succ b ih => rw [VariableOrbitProjectKernel.step,map_mul,ih,inv,pow_succ']

theorem eval_iterate (inv : ∀ x, χ (ρ x)=χ x) (b i : ℕ) (x : J) :
    χ ((norm ρ b)^[i] x) = χ x ^ (b^i:ℕ) := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply',eval_norm inv,ih,←pow_mul,←pow_succ]

theorem weight (c : Cyclic q 2 ρ j) (inv : ∀ x, χ (ρ x)=χ x)
    (conj : Function.Semiconj σ ρ ρ^[b]) (cm : Function.Commute σ j)
    {x : J} {i : ℕ} (neg : norm j 2 x=1)
    (fix : σ ((D ρ)^[i] x)=(D ρ)^[i] x) : χ (σ x) ^ (b^i:ℕ) = χ x := by
  rw [←eval_iterate inv,lift c conj cm neg fix]

#print axioms lift
#print axioms weight

end
end Proofs.Beal.VariableOrbitProjectWeight
