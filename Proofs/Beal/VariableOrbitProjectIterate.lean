module

public import Proofs.Beal.VariableOrbitProjectLift
import Mathlib.Tactic

/-! # Iterating a local division while retaining its first digit -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectIterate
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {R K J : Type*} [CommRing R] [Field K] [CommGroup J]

/-- One local division, including its prescribed residue on every disk. -/
def Division (g : ℕ) (π c : R) (red : R →+* K) (A : (Fin g → R) → J) : Prop :=
  ∀ (s : ℕ), 2 ≤ s → ∀ (W : Fin g → R), ∃ U : Fin g → R,
    (∀ i, red (U i) = red (W i) / red c) ∧
    A (fun i => π^s * U i) ^ (2*g+1) = A (fun i => π^(s+2*g) * W i)

variable {g s : ℕ} {π c : R} {red : R →+* K} {A : (Fin g → R) → J}

/-- The parameter s is the *final* depth. In particular, the construction
does not require canonical choices of any of the intermediate divisions. -/
theorem iterate (step : Division g π c red A) (deep : 2 ≤ s) (n : ℕ) (W : Fin g → R) :
    ∃ U : Fin g → R, (∀ i, red (U i) = red (W i) / (red c)^n) ∧
      A (fun i => π^s * U i) ^ ((2*g+1)^n) =
        A (fun i => π^(s+2*g*n) * W i) := by
  induction n generalizing W with
  | zero => exact ⟨W, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨V,hV,pV⟩ := step (s+2*g*n) (by omega) W
    obtain ⟨U,hU,pU⟩ := ih V
    refine ⟨U,fun i => ?_,?_⟩
    · rw [hU,hV,div_div, pow_succ']
    · rw [pow_succ, pow_mul, pU, pV, Nat.mul_succ, ← Nat.add_assoc]

#print axioms iterate

end
end Proofs.Beal.VariableOrbitProjectIterate
