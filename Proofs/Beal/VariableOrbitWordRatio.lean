module

public import Proofs.Beal.VariableOrbitWordTransfer
import Mathlib.Tactic

/-! # Recover every consecutive ratio on a finite doubling orbit -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitWordRatio
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitPairTransfer VariableOrbitTamePlaces
variable {G : Type*} [CommGroup G] (R : G →* G)

def ratio (h : G) := h/R h

theorem equation (h : G) : target R h = ((ratio R h)^2 / R (ratio R h))^2 := by
  rw [target,ratio,map_div,div_pow h (R h),div_div_div_eq,←pow_succ]

theorem shift {d h : G} (br : Branch R h d) (i : ℕ) :
    Branch R (R^[i] h) (R^[i] d) := by
  induction i with
  | zero => exact br
  | succ i ih =>
    simp only [Function.iterate_succ_apply']
    rcases ih with e|⟨c,hc,e⟩
    · left
      rw [e,map_pow,map_div]
    · right
      exact ⟨c,hc,by rw [e,map_mul,map_pow,map_div,map_pow,hc]⟩

theorem step (A : Subgroup G) {q : ℕ} (odd : Nat.Coprime 2 q) (tors : ∀ z : G, z^q=1)
    {h d : G} (br : Branch R h d) (hd : d ∈ A) (hr : R d ∈ A) :
    (ratio R h)^2 / R (ratio R h) ∈ A :=
  unscale A odd (tors _) (by rw [←equation];exact combine R br A hd hr)

/-- In the quotient by A, consecutive terms are related by squaring.
Only the values along this orbit are used. A need not be R-stable. -/
theorem chain (A : Subgroup G) {x : G} (n : ℕ)
    (link : ∀ j < n, (R^[j] x)^2/R^[j+1] x ∈ A) :
    x^(2^n) / R^[n] x ∈ A := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := A.mul_mem (A.pow_mem (ih (fun j hj => link j (by omega))) 2)
      (link n (by omega))
    rw [div_pow,div_mul_div_cancel,←pow_mul,←pow_succ] at a
    exact a

theorem recover (A : Subgroup G) {q n : ℕ} (odd : Nat.Coprime 2 q)
    (tors : ∀ z : G, z^q=1) (cop : Nat.Coprime (2^n-1) q)
    {h d : G} (br : Branch R h d) (period : R^[n] h=h)
    (images : ∀ i ≤ n, R^[i] d ∈ A) : ratio R h ∈ A := by
  have comm : ∀ i, R^[i] (ratio R h)=ratio R (R^[i] h) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply',ratio,map_div,ratio]
  have z := chain R A (x:=ratio R h) n (by
    intro j hj
    rw [Function.iterate_succ_apply',comm]
    apply step R A odd tors (shift R br j) (images j hj.le)
    simpa only [Function.iterate_succ_apply'] using images (j+1) hj)
  rw [comm,period,←pow_sub_one_mul (by positivity : (2:ℕ)^n ≠ 0) (ratio R h),mul_div_cancel_right] at z
  exact unscale A cop (tors _) z

#print axioms shift
#print axioms chain
#print axioms recover

end
end Proofs.Beal.VariableOrbitWordRatio
