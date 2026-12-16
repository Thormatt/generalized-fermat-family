module

public import Proofs.Beal.VariableOrbitReverseCharacter
public import Proofs.Beal.VariableOrbitBernoulliRows
import Mathlib.Tactic

/-! # Evaluation of a moment polynomial at an odd character -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitReverseEvaluation
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset Polynomial
open VariableOrbitBernoulliRows (form oddPart)
open VariableOrbitBernoulliRational (entry)
open VariableOrbitReverseCharacter (full)
open VariableOrbitGroupPolynomial (powers)
variable {p : ℕ} [hp : Fact p.Prime] {g : (ZMod p)ˣ} {z : ℂ}
local notation "U" => (ZMod p)ˣ

omit hp in
theorem root : aeval z (oddPart p)=0 ↔ z^((p-1)/2)= -1 := by
  rw [oddPart,map_add,map_pow,aeval_X,map_one,add_eq_zero_iff_eq_neg]

theorem evaluation (gen : orderOf g=p-1) (χ : DirichletCharacter ℂ p)
    (values : ∀ i : ℕ, χ ((g^i:U):ZMod p)=z^i) (n : ℕ) :
    aeval z (form g n) = ∑ a : ZMod p, (entry p n a.val:ℂ) * χ a := by
  let F (a : ZMod p) := (entry p n a.val:ℂ)*χ a
  have e : (∑ u : U, F u) = ∑ a : ZMod p, F a := by
    apply Fintype.sum_of_injective (fun u : U => (u:ZMod p)) Units.val_injective
    · intro a bad
      have h : a = 0 := by
        by_contra nz
        exact bad ⟨Units.mk0 a nz,rfl⟩
      simp [F,h,χ.map_zero' hp.out.ne_one]
    intro u
    rfl
  change _ = ∑ a : ZMod p, F a
  rw [←e,←full gen,sum_image (powers gen),form,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_mul,map_pow,aeval_X,aeval_C]
  simp only [F,values]
  rfl

#print axioms root
#print axioms evaluation

end
end Proofs.Beal.VariableOrbitReverseEvaluation
