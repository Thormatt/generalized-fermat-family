module

public import Proofs.Beal.VariableOrbitOddMomentApply
import Mathlib.Tactic

/-! # Comparison of full columns with the cut at a single divisor -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepBalanced
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset VariableOrbitOddMomentCarry VariableOrbitOddMomentFloor
open VariableOrbitOddMomentPower (Test)
open VariableOrbitOddMomentPeriod (anti_row)
variable {p q A a : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] {l d : ZMod q}

def prior (F : ℕ → ZMod q) (n : ℕ) := pre F n - F n

theorem next (F : ℕ → ZMod q) (n : ℕ) : prior F (n+1)=prior F n+F n := by
  simp only [prior,pre,sum_Ico_succ_top (show 1≤n+1 by omega)]
  abel

theorem previous (F : ℕ → ZMod q) (n : ℕ) : prior F (n+1) = pre F n := by
  rw [next,prior,sub_add_cancel]

theorem geo (h : l≠1) (e : l^A=1) : ∑ t ∈ range A, l^t=0 := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr h)
  rw [zero_mul,geom_sum_mul,e,sub_self]

theorem zero (nl : l≠0) (ne : l≠1) (dv : q-1∣A) (a u : ℕ) (d : ZMod q) :
    ∑ t ∈ range A, row a l d (q*t+u) = 0 := by
  have z : l^A=1 := by
    obtain ⟨k,hk⟩ := dv
    rw [hk,pow_mul,ZMod.pow_card_sub_one_eq_one nl,one_pow]
  simp_rw [Nat.mul_comm q _,Nat.add_comm _ u,row,series_step,reflected_step a nl d]
  rw [sum_sub_distrib,←mul_sum,←mul_sum,geo ne z,
    geo (inv_ne_one.mpr ne) (by rw [inv_pow,z,inv_one]),mul_zero,mul_zero,sub_zero]

theorem constant (nl : l≠0) (ne : l≠1) (dv : q-1∣A) (a u : ℕ) (d : ZMod q) :
    ∑ t ∈ range A, prior (row a l d) (q*t+u) =
    ∑ t ∈ range A, prior (row a l d) (q*t) := by
  induction u with
  | zero => simp
  | succ u ih =>
    simp_rw [←Nat.add_assoc _ u 1,next]
    rw [sum_add_distrib,zero nl ne dv,add_zero,ih]

theorem origin (lt : q<p) (hl : 2<q) (nl : l≠0) (e : p+1=q*A)
    (test : Test p (row (p%span q) l d)) :
    ∑ t ∈ range A, prior (row (p%span q) l d) (q*t) =
      prior (row (p%span q) l d) 0 := by
  have pos := (Nat.pos_of_ne_zero (show A≠0 by intro h;rw [h,mul_zero] at e;omega))
  have ca : A.Coprime p := by
    have h : (q*A).Coprime p := by rw [←e];simp
    exact Nat.Coprime.of_dvd_left (dvd_mul_left _ _) h
  have c := cut_zero hl (anti_row nl d p) test lt pos ca
  rw [←sum_range_add_sum_Ico _ (show 1≤A by omega),sum_range_one,Nat.mul_zero]
  suffices h : ∑ t ∈ Ico 1 A, prior (row (p%span q) l d) (q*t) = 0 by rw [h,add_zero]
  refine Eq.trans ?_ c
  apply sum_congr rfl
  intro t ht
  obtain ⟨t1,t2⟩ := mem_Ico.mp ht
  have u : p*t/A+1=q*t := by
    have w := congrArg (· * t) e
    have top : p*t/A < q*t := by
      apply (Nat.div_lt_iff_lt_mul pos).mpr
      nlinarith
    have low : q*t < p*t/A+1+1 := by
      have z := Nat.lt_mul_div_succ (p*t) pos
      by_contra! b
      nlinarith [Nat.mul_le_mul_left A b]
    omega
  rw [←u,previous]

#print axioms constant
#print axioms origin

end
end Proofs.Beal.VariableOrbitOddDeepBalanced
