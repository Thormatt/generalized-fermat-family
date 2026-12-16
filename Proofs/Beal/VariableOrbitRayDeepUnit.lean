module

public import Proofs.Beal.VariableLimits
import Mathlib.Tactic

/-! # Deep principal units are odd powers in the completed ring

For q odd, (1+qX)^q = 1+q²(X+qP(X)) with an integral polynomial P.
Iterating X ↦ a−qP(X) lifts any 1+q²a to a q-th power.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayDeepUnit
open Polynomial VariableCusp
set_option maxHeartbeats 1100000

variable {R : Type*} [CommRing R]

theorem odd_expansion (g : ℕ) (x : R) :
    ∃ b : R, (1+x)^(2*g+1) =
      1+(2*g+1:R)*x+(2*g+1:R)*g*x^2 + x^3*b := by
  induction g with
  | zero =>
    exact ⟨0,by simp⟩
  | succ g ih =>
    obtain ⟨b,e⟩ := ih
    refine ⟨b*(1+x)^2+(2*g+1:R)^2+(2*g+1:R)*g*x,?_⟩
    rw [show 2*(g+1)+1=(2*g+1)+2 by omega,pow_add,e,Nat.cast_succ]
    ring

variable {q : ℕ}

theorem expansion (odd : Odd q) :
    ∃ P : R[X], ∀ x : R, (1+q*x)^q = 1+(q:R)^2*(x+q*P.eval x) := by
  obtain ⟨g,hg⟩ := odd
  have h : (2*g+1:R[X])=q := by rw [hg];push_cast;rfl
  obtain ⟨B,e⟩ := odd_expansion g ((q:R[X])*X)
  rw [←hg,h] at e
  refine ⟨(g:R[X])*X^2+X^3*B,?_⟩
  intro x
  have ev := congrArg (evalRingHom x) e
  simp only [map_pow,map_add,map_one,map_mul,map_natCast,coe_evalRingHom,eval_X] at ev
  rw [ev]
  simp only [eval_add,eval_mul,eval_pow,eval_X,eval_natCast]
  ring

variable [IsAdicComplete (Ideal.span {(q:R)}) R]

theorem solve (a : R) (P : R[X]) : ∃ x : R, x+q*P.eval x=a := by
  let F (x:R) := a - q*P.eval x
  have gain {i : ℕ} {x y:R} (h : (q:R)^i ∣ x-y) : (q:R)^(i+1) ∣ F x-F y := by
    rw [show F x-F y= -(q*(P.eval x-P.eval y)) by dsimp [F];ring,dvd_neg,pow_succ']
    exact mul_dvd_mul_left _ (h.trans (sub_dvd_eval_sub x y P))
  let u : ℕ→R := fun n => F^[n] a
  have step (i:ℕ) : (q:R)^(i+1) ∣ u (i+1)-u i := by
    induction i with
    | zero =>
      change (q:R)^1 ∣ F a-a
      rw [show F a-a= -(q*P.eval a) by dsimp [F];ring,pow_one,dvd_neg]
      exact dvd_mul_right _ _
    | succ i ih =>
      have e (j:ℕ) : u (j+1)=F (u j) := Function.iterate_succ_apply' _ _ _
      rw [e (i+1),e i]
      rw [e i] at ih
      exact gain ih
  obtain ⟨x,hx⟩ := exists_limit step
  have e : F x - x = 0 := by
    apply separated (q:=q)
    intro i
    have k := gain (hx i)
    have t := hx (i+1)
    rw [show u (i+1)=F (u i) from Function.iterate_succ_apply' _ _ _] at t
    have d := dvd_sub k t
    rw [sub_sub_sub_cancel_right] at d
    exact (pow_dvd_pow _ (Nat.le_succ _)).trans d
  exact ⟨x,eq_sub_iff_add_eq.mp (sub_eq_zero.mp e).symm⟩

theorem power (odd : Odd q) (a : R) :
    ∃ x : R, (1+q*x)^q=1+(q:R)^2*a := by
  obtain ⟨P,hP⟩ := expansion (R:=R) odd
  obtain ⟨x,hx⟩ := solve (q:=q) a P
  exact ⟨x,by rw [hP,hx]⟩

#print axioms solve
#print axioms power
end Proofs.Beal.VariableOrbitRayDeepUnit
