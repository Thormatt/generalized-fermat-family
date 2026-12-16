module

public import Proofs.Beal.VariableOrbitPairTransfer
import Mathlib.Tactic

/-! # Any supported word of translated differences at compatible places -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitWordTransfer
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitTameNormalize VariableOrbitTamePlaces VariableOrbitCubicTransfer
variable {G F : Type*} [CommGroup G] [CommGroup F]
  (R : G →* G)

def word (d : G) : List (ℕ × ℤ) → G
  | [] => 1
  | (i,c)::w => (R^[i] d)^c * word d w

theorem word_mem (A : Subgroup G) {d : G} (w : List (ℕ × ℤ))
    (used : ∀ t ∈ w, R^[t.1] d ∈ A) : word R d w ∈ A := by
  induction w with
  | nil => exact A.one_mem
  | cons t w ih =>
    obtain ⟨i,c⟩ := t
    rw [word]
    exact A.mul_mem (A.zpow_mem (used (i,c) (List.mem_cons_self ..)) c)
      (ih (fun u hu => used u (List.mem_cons_of_mem _ hu)))

variable (P : Subgroup G) (J S τ : G →* G) (f : G →* F) {q r b : ℕ}
  (stable : ∀ z ∈ P, R z ∈ P) (jr : Function.Commute J R) (sr : Function.Commute S R)
  (conj : ∀ z, τ (R z)=R (τ^[r] z)) (cop : r.Coprime q) (tors : ∀ z : G, z^q=1)
  {d x : G} (fixed : τ d=d) (eq : τ x/x=d)

include fixed eq conj in
theorem translated (i : ℕ) :
    τ (R^[i] d)=R^[i] d ∧ τ (R^[i] x)/(R^[i] x)=(R^[i] d)^(r^i) := by
  induction i with
  | zero => simpa using And.intro fixed eq
  | succ i ih =>
    simp only [Function.iterate_succ_apply']
    have hi : τ ((R^[i] d)^(r^i))=(R^[i] d)^(r^i) := by rw [map_pow,ih.1]
    exact ⟨by rw [conj,Function.iterate_fixed ih.1],by
      rw [VariableOrbitCubicTrace.rotated R τ conj hi ih.2,map_pow,←pow_mul,pow_succ]⟩

include stable jr sr conj cop tors fixed eq

theorem access (hx : x ∈ space P J S b) (i : ℕ) (hi : f (R^[i] x)=1) :
    R^[i] d ∈ differences P J S τ f b := by
  apply unscale _ (cop.pow_left i) (tors _)
  refine (mem P J S τ f b).mpr ⟨R^[i] x,?_,hi,(translated R τ conj fixed eq i).2⟩
  clear hi
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact acts P J S b R stable jr sr ih

theorem obstruction (hx : x ∈ space P J S b) (w : List (ℕ × ℤ))
    (used : ∀ t ∈ w, f (R^[t.1] x)=1)
    (det : Detects τ J S f (· ∈ P) b (word R d w)) : False :=
  (outside P J S τ f b).mpr det (word_mem R _ w fun t ht =>
    access R P J S τ f stable jr sr conj cop tors fixed eq hx _ (used t ht))

#print axioms translated
#print axioms access
#print axioms obstruction

end
end Proofs.Beal.VariableOrbitWordTransfer
