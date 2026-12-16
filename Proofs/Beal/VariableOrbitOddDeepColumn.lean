module

public import Proofs.Beal.VariableOrbitOddDeepBalanced
import Mathlib.Tactic

/-! # Exact threshold lengths in a divisor cut -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepColumn
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset VariableOrbitOddDeepBalanced
open VariableOrbitOddMomentFloor (pre)
open VariableOrbitOddMomentSplit (split_down)
open VariableOrbitOddMomentThreshold (parts)
open VariableOrbitOddMomentCarry (row span)
open VariableOrbitOddMomentPower (Test)
variable {p q A h B b : ℕ}

theorem length (base : p+1=q*A) (split : A=h*B) (hb : b<h) (pos : 0<b) :
    p*b/h+1-q*b/h*A=B*(q*b%h) := by
  have hh : 0<h := by omega
  have eq : p*b+b=h*(B*(q*b)) := by
    rw [←Nat.succ_mul,Nat.succ_eq_add_one,base,split]; ring
  have s : p*b/h+1=B*(q*b) := by
    have up : p*b/h < B*(q*b) := (Nat.div_lt_iff_lt_mul hh).mpr (by nlinarith)
    have low : B*(q*b) < p*b/h+1+1 := by
      have z := Nat.lt_mul_div_succ (p*b) hh
      by_contra! u
      nlinarith [Nat.mul_le_mul_left h u]
    omega
  rw [s,split]
  have e := congrArg (B * ·) (Nat.mod_add_div (q*b) h)
  have f : B*(q*b%h)+q*b/h*(h*B)=B*(q*b) := by
    rw [←e]; ring
  omega

variable [hp : Fact p.Prime] [hq : Fact q.Prime] {l d : ZMod q}

theorem compute (lt : q<p) (hl : 2<q) (nl : l≠0) (ne : l≠1)
    (dv : q-1∣A) (base : p+1=q*A) (split : A=h*B) (hb : b<h) (pos : 0<b)
    (test : Test p (row (p%span q) l d)) :
    ∑ t ∈ range A, pre (row (p%span q) l d) (p*(h*t+b)/(h*A)) =
      prior (row (p%span q) l d) 0 +
      ∑ t ∈ range (B*(q*b%h)), row (p%span q) l d (q*t+q*b/h) := by
  let F := row (p%span q) l d
  let G := fun t => prior F (q*t+q*b/h)
  have le : B*(q*b%h)≤A := by
    rw [split,Nat.mul_comm h]
    exact Nat.mul_le_mul_left _ (Nat.mod_lt _ (by omega : 0<h)).le
  have eq := parts (fun t => G t + F (q*t+q*b/h)) G le
  rw [sum_add_distrib,show ∑ t ∈ range A, G t = prior F 0 from
    (constant nl ne dv _ _ d).trans (origin lt hl nl base test)] at eq
  refine Eq.trans ?_ (eq.trans (by unfold F;abel))
  apply sum_congr rfl
  intro t ht
  have a := split_down (by omega : 0<h) hb (mem_range.mp ht) base
  rw [length base split hb pos] at a
  rw [←previous,a]
  split <;> simp [G,F,next]

#print axioms compute

end
end Proofs.Beal.VariableOrbitOddDeepColumn
