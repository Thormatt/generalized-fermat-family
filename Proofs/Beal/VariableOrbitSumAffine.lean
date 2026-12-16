module

public import Proofs.Beal.VariableOrbitSumTransfer
import Mathlib.Tactic

/-! # A single weighted expression modulo independent torsion lines -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSumAffine
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitWordTransfer (word)
variable {I G F : Type*} [CommGroup G] [CommGroup F]

def eval (x : I → F) : List (I × ℤ) → F
  | [] => 1
  | (i,c)::u => x i ^ c * eval x u

def indices (j : I → ℕ) (u : List (I × ℤ)) : List (ℕ × ℤ) :=
  u.map (fun t => (j t.1,t.2))

theorem image (R : G →* G) (f : G →* F) (d : G) (j : I → ℕ)
    (u : List (I × ℤ)) :
    f (word R d (indices j u)) = eval (fun i => f (R^[j i] d)) u := by
  induction u with
  | nil => simp [word,eval,indices]
  | cons t u ih =>
    obtain ⟨i,c⟩ := t
    rw [show indices j ((i,c)::u)=(j i,c)::indices j u from rfl,
      word,map_mul,map_zpow,ih,eval]

theorem affine (B : Subgroup F) {x a t : I → F} (u : List (I × ℤ))
    (rel : ∀ i, ∃ m : ℤ, x i=a i*t i^m)
    (torsion : ∀ c ∈ u, t c.1 ^ c.2 ∈ B) :
    eval x u / eval a u ∈ B := by
  induction u with
  | nil => simp [eval]
  | cons c u ih =>
    obtain ⟨i,v⟩ := c
    obtain ⟨m,hm⟩ := rel i
    simp only [eval]
    rw [mul_div_mul_comm,hm,mul_zpow,mul_div_cancel_left,←zpow_mul,mul_comm m,zpow_mul]
    exact B.mul_mem (B.zpow_mem (torsion (i,v) (List.mem_cons_self ..)) m)
      (ih (fun k hk => torsion k (List.mem_cons_of_mem _ hk)))

theorem combine (R : G →* G) (f : G →* F) (B : Subgroup F) (d : G)
    (j : I → ℕ) {a t : I → F} (u : List (I × ℤ))
    (rel : ∀ i, ∃ m : ℤ, f (R^[j i] d)=a i*t i^m)
    (torsion : ∀ c ∈ u, t c.1 ^ c.2 ∈ B) (cancel : eval a u ∈ B) :
    f (word R d (indices j u)) ∈ B := by
  rw [image]
  simpa only [div_mul_cancel] using B.mul_mem (affine B u rel torsion) cancel

#print axioms combine

end
end Proofs.Beal.VariableOrbitSumAffine
