module

public import Proofs.Beal.VariableOrbitOddDeepReflect
import Mathlib.Tactic

/-! # The reflected divisor calculation with squared weights -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepDouble
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset VariableOrbitOddMomentCarry VariableOrbitOddDeepGeometric
open VariableOrbitOddDeepCut (cut short)
open VariableOrbitOddDeepReflect (flip)
open VariableOrbitOddDeepBalanced (prior)
open VariableOrbitOddMomentPower (Test)
variable {p q A a h B b : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] {l d : ZMod q}

theorem twice (nl : l≠0) (ne : l≠1) (e : span q∣a+1)
    (d : ZMod q) (dv : q-1∣h) (r : B%(q-1)=2) (hb : b<h)
    {u : ℕ} (hu : u<q) :
    ∑ t ∈ range (B*(q*b%h)), row a l d (q*t+u) =
      weight l (2*b) * series a l d u + weight l (2*(h-b)) * series a l d (q-1-u) := by
  have t : l^(B*(q*b%h)) = l^(2*b) := by
    have x : l^B=l^2 := by
      conv_lhs => rw [←Nat.mod_add_div B (q-1)]
      rw [r,pow_add,pow_mul l (q-1),ZMod.pow_card_sub_one_eq_one nl,one_pow,mul_one]
    have y : l^h=1 := by
      obtain ⟨k,hk⟩ := dv
      rw [hk,pow_mul,ZMod.pow_card_sub_one_eq_one nl,one_pow]
    have s := congrArg (fun n => l^n) (Nat.mod_add_div (q*b) h)
    have eq : l^(q*b%h)=l^b := by
      simpa only [pow_add,pow_mul,y,one_pow,mul_one,ZMod.pow_card] using s
    rw [pow_mul,x,←pow_mul,mul_comm 2,pow_mul,eq,mul_comm 2,pow_mul]
  have dv' : q-1∣2*h := dvd_mul_of_dvd_right dv _
  rw [two nl ne e d hu,Nat.mul_sub,←inv_weight nl ne t dv' (Nat.mul_le_mul_left 2 hb.le),
    show weight l (B*(q*b%h)) = weight l (2*b) from by rw [weight,weight,t]]
  ring

theorem weighted (lt : q<p) (hl : 2<q) (nl : l≠0) (ne : l≠1)
    (base : p+1=q*A) (split : A=h*B) (dv : q-1∣h) (r : B%(q-1)=2)
    (nh : (h:ZMod q)≠0) (zero : prior (row (p%span q) l d) 0=0)
    (test : Test p (row (p%span q) l d)) :
    ∑ b ∈ range h, (1-(l^2)^b)*series (p%span q) l d (q*b/h) = 0 := by
  have da : q-1∣A := by rw [split]; exact dvd_mul_of_dvd_left dv _
  have bd : span q ∣ p%span q+1 := by
    have u := (Nat.mod_modEq p (span q)).add_right 1
    exact (u.dvd_iff (dvd_refl _)).mpr (by rw [base]; exact Nat.mul_dvd_mul_left _ da)
  have c := cut lt hl nl ne da base split test
  rw [zero,mul_zero,zero_add] at c
  let f := fun b => weight l (2*b) * series (p%span q) l d (q*b/h)
  have part (b : ℕ) (hb : b∈Ico 1 h) :
      short (row (p%span q) l d) h B b = f b + f (h-b) := by
    obtain ⟨hu,eq⟩ := flip nh hb
    unfold short f
    rw [twice nl ne bd d dv r (mem_Ico.mp hb).2 hu,eq]
  rw [sum_congr rfl part,sum_add_distrib,←VariableOrbitOddMomentFold.reflect f h,←two_mul] at c
  have two : (2:ZMod q)≠0 := by
    rw [←Nat.cast_ofNat,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hl
  have z := (mul_eq_zero.mp c).resolve_left two
  have hh : 1≤h := Nat.pos_of_ne_zero (by intro e; rw [e,Nat.cast_zero] at nh; contradiction)
  rw [←sum_range_add_sum_Ico _ hh,sum_range_one,pow_zero,sub_self,zero_mul,zero_add]
  simp only [f,weight,pow_mul,div_mul_eq_mul_div,←Finset.sum_div] at z
  exact (div_eq_zero_iff.mp z).resolve_right (sub_ne_zero.mpr (Ne.symm ne))

#print axioms weighted

end
end Proofs.Beal.VariableOrbitOddDeepDouble
