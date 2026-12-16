module

public import Proofs.Beal.VariableOrbitOddMomentTower
public import Proofs.Beal.VariableOrbitOddMomentReduce
public import Proofs.Beal.VariableOrbitOddMomentPeriod
import Mathlib.Tactic

/-! # Every periodic grid test is necessary for a vanishing Jacobi moment -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentApply
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitOddMomentGrid
open VariableOrbitOddMomentCycle (Balanced)
open VariableOrbitOddMomentFloor (pre cut_zero)
open VariableOrbitOddMomentPower (Test)
open VariableOrbitOddMomentCarry (row span)
open VariableOrbitOddMomentPeriod (anti_row)
open VariableOrbitOddMomentBlock (cut_mod)
variable {p q A H a m : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] {up add : Bool}

theorem neighbors (eq : p+(if add then 0 else 1)=H*a+(if add then 1 else 0)) :
    (0<H ∧ 0<a) ∧ (Nat.Coprime H p ∧ Nat.Coprime a p) := by
  have aux : 0<H*a ∧ (H*a).Coprime p := by
    have pos := hp.out.one_lt
    cases add
    · change p+1=H*a at eq
      rw [←eq,Nat.coprime_self_add_left]
      exact ⟨by omega,Nat.coprime_one_left _⟩
    change p=H*a+1 at eq
    rw [show H*a=p-1 by omega,Nat.coprime_self_sub_left pos.le]
    exact ⟨by omega,Nat.coprime_one_left _⟩
  exact ⟨⟨Nat.pos_of_ne_zero fun e => by have := aux.1; simp [e] at this,
    Nat.pos_of_ne_zero fun e => by have := aux.1; simp [e] at this⟩,Nat.coprime_mul_iff_left.mp aux.2⟩

theorem tower_zero (hlq : 2<q) (lt : q<p)
    (eq : p+(if up then 0 else 1)=q*A+(if up then 1 else 0))
    (eq' : p+(if add then 0 else 1)=H*a+(if add then 1 else 0))
    (hm : 0<m) (cm : m.Coprime p) {l d : ZMod q} (nl : l≠0) (hl : l≠1)
    (test : Test p (row (p%span q) l d))
    (bal : Balanced (pre (row (p%span q) l d)))
    (edge : add=false → pre (row (p%span q) l d) (span q-1)=0 ∧
      pre (row (p%span q) l d) ((p-1)%span q) = pre (row (p%span q) l d) (p%span q))
    (full : block q (pre (row (p%span q) l d)) up add (A%(q-1)) (a%(m*(q-1))) m=0) :
    tower q (pre (row (p%span q) l d)) up add
      (A%(q-1)) (H%(q*m*(q-1))) (a%(m*(q-1))) m=0 := by
  have pos : 1<q := by omega
  have a' := neighbors eq
  have h' := neighbors eq'
  have cop := cm.mul_left h'.2.1
  have z := cut_zero hlq (anti_row nl d p) test lt
    (Nat.mul_pos (Nat.mul_pos hm h'.1.1) a'.1.2) (cop.mul_left a'.2.2)
  rw [VariableOrbitOddMomentTower.identity pos hp.out.pos h'.1.1 hm cop eq eq' _
    (cut_mod nl hl _ _) bal edge,VariableOrbitOddMomentReduce.reduce _ _ _ _ _ _ _ pos full] at z
  exact z

#print axioms neighbors
#print axioms tower_zero

end
end Proofs.Beal.VariableOrbitOddMomentApply
