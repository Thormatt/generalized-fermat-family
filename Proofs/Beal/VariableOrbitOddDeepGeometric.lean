module

public import Proofs.Beal.VariableOrbitOddDeepRow
public import Proofs.Beal.VariableOrbitOddDeepColumn
import Mathlib.Tactic

/-! # Reading a divisor cut by two geometric sums -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepGeometric
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset VariableOrbitOddMomentCarry
open VariableOrbitOddDeepRow (opposite)
variable {q a A h B b : ℕ} [hq : Fact q.Prime] {l d : ZMod q}

def weight (l : ZMod q) (i : ℕ) := (1-l^i)/(1-l)

theorem sum_eq (ne : l≠1) (i : ℕ) : ∑ t ∈ range i, l^t = weight l i := by
  rw [weight,eq_div_iff (sub_ne_zero.mpr (Ne.symm ne)),←neg_sub l,
    mul_neg,geom_sum_mul,neg_sub]

theorem two (nl : l≠0) (ne : l≠1) (e : span q∣a+1)
    (d : ZMod q) {u : ℕ} (hu : u<q) (v : ℕ) :
    ∑ t ∈ range v, row a l d (q*t+u) =
      weight l v * series a l d u + weight (l⁻¹) v * (-series a l d (q-1-u)/l) := by
  simp_rw [Nat.mul_comm q _,Nat.add_comm _ u,row,series_step,reflected_step a nl d]
  rw [sum_sub_distrib,←mul_sum,←mul_sum,sum_eq ne,sum_eq (inv_ne_one.mpr ne),
    opposite nl d e hu,neg_div,mul_div_cancel_right₀ _ nl]
  ring

theorem power (nl : l≠0) (dv : q-1∣h) (r : B%(q-1)=1) (b : ℕ) :
    l^(B*(q*b%h)) = l^b := by
  have x : l^B=l := by
    conv_lhs => rw [←Nat.mod_add_div B (q-1)]
    rw [r,pow_add,pow_one,pow_mul,ZMod.pow_card_sub_one_eq_one nl,one_pow,mul_one]
  have y : l^h=1 := by
    obtain ⟨k,hk⟩ := dv
    rw [hk,pow_mul,ZMod.pow_card_sub_one_eq_one nl,one_pow]
  rw [pow_mul,x]
  have s := congrArg (fun n => l^n) (Nat.mod_add_div (q*b) h)
  simpa only [pow_add,pow_mul,y,one_pow,mul_one,ZMod.pow_card] using s

theorem inv_weight (nl : l≠0) (ne : l≠1) {v : ℕ}
    (e : l^v=l^b) (dv : q-1∣h) (le : b≤h) :
    weight (l⁻¹) v * (-1/l) = weight l (h-b) := by
  have z : l^(h-b)=(l^b)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [←pow_add,Nat.sub_add_cancel le]
    obtain ⟨k,hk⟩ := dv
    rw [hk,pow_mul,ZMod.pow_card_sub_one_eq_one nl,one_pow]
  have n : 1-l ≠ 0 := sub_ne_zero.mpr (Ne.symm ne)
  have ni : 1-l⁻¹ ≠ 0 := sub_ne_zero.mpr (Ne.symm (inv_ne_one.mpr ne))
  rw [weight,weight,inv_pow,e,z]
  generalize (l^b)⁻¹ = u
  field_simp
  ring

theorem forward (nl : l≠0) (ne : l≠1) (e : span q∣a+1)
    (d : ZMod q) (dv : q-1∣h) (r : B%(q-1)=1) (hb : b<h)
    {u : ℕ} (hu : u<q) :
    ∑ t ∈ range (B*(q*b%h)), row a l d (q*t+u) =
      weight l b * series a l d u + weight l (h-b) * series a l d (q-1-u) := by
  have t := power nl dv r b
  rw [two nl ne e d hu,←inv_weight nl ne t dv hb.le,
    show weight l (B*(q*b%h)) = weight l b from by rw [weight,weight,t]]
  ring

#print axioms forward

end
end Proofs.Beal.VariableOrbitOddDeepGeometric
