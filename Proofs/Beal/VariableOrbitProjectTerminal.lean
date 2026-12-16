module

public import Proofs.Beal.VariableOrbitProjectIterate
import Mathlib.Tactic

/-! # The endpoint of repeated division from a single disk -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectTerminal
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitProjectIterate
variable {R K J : Type*} [CommRing R] [Field K] [CommGroup J]
variable {g m : ℕ} {π c : R} {red : R →+* K} {A : (Fin g → R) → J}

/-- The initial ordinate at disk zero, written without division in R. -/
def start (g : ℕ) (π c : R) (m : ℕ) (v : R) (i : Fin g) : R :=
  π^(g-1+2*g*(m-1)) * (if i.val = 0 then c^m*v else 0)

theorem first (hg : 3 ≤ g) (hm : 2 ≤ m) (ram : ((2*g+1:ℕ):R) = π^(2*g)*c)
    (v : R) (i : Fin g) :
    π^(g+1) * start g π c m v i =
      if i.val = 0 then ((2*g+1:ℕ):R)^m * v else 0 := by
  have hs : g+1 + (g-1+2*g*(m-1)) = (2*g)*m := by
    rw [← Nat.add_assoc, show g+1+(g-1)=2*g by omega, Nat.mul_sub, Nat.mul_one]
    have : 2*g ≤ 2*g*m := Nat.le_mul_of_pos_right _ (by omega)
    omega
  rw [start, ← mul_assoc, ← pow_add, hs, ram, mul_pow, pow_mul]
  split <;> simp [mul_assoc]

theorem off {i : Fin g} (hi : i.val ≠ 0) (π c : R) (m : ℕ) (v : R) :
    start g π c m v i = 0 := by simp [start,hi]

/-- At the final depth g-1, the leading digits lie at depth 2g in the
unscaled ordinate. Only the first residue survives. -/
theorem terminal (hg : 3 ≤ g) (hm : 2 ≤ m) (hc : red c ≠ 0)
    (step : Division g π c red A) (v : R) :
    ∃ u : Fin g → R, A u ^ ((2*g+1)^(m-1)) = A (start g π c m v) ∧
      ∀ i, ∃ z : R, π^(g+1)*u i = π^(2*g)*z ∧
        red z = if i.val = 0 then red c * red v else 0 := by
  let W : Fin g → R := fun i => if i.val = 0 then c^m*v else 0
  obtain ⟨U,hu,pu⟩ := iterate step (s:=g-1) (by omega) (m-1) W
  refine ⟨fun i => π^(g-1) * U i,pu,fun i => ⟨U i,?_,?_⟩⟩
  · rw [← mul_assoc, ← pow_add, show g+1+(g-1) = 2*g by omega]
  · rw [hu, div_eq_iff (pow_ne_zero _ hc)]
    by_cases hi : i.val = 0
    · simp only [W, hi, ite_true, map_mul, map_pow]
      rw [show (red c)^m = (red c)^(m-1) * red c by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
      ring
    · simp [W,hi]

#print axioms first
#print axioms off
#print axioms terminal

end
end Proofs.Beal.VariableOrbitProjectTerminal
