module

public import Proofs.Beal.VariableOrbitOddMomentSpecial
import Mathlib.Tactic

/-! # Zero mass and first moment on full blocks -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentBlock
open Finset VariableOrbitOddMomentFold VariableOrbitOddMomentCarry
open VariableOrbitOddMomentPower VariableOrbitOddMomentFloor
noncomputable section
set_option maxHeartbeats 900000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {l d : ZMod q}

section Geometric
variable {f : ℕ → ZMod q} (nl : l≠0) (hl : l≠1)
    (seq : ∀ n j : ℕ, f (n+j*q) = f n*l^j)
include nl hl seq

theorem vanish : pre f (span q) = 0 := by
  have h : ∑ j ∈ range (q-1), l^j = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hl)
    rw [geom_sum_mul,ZMod.pow_card_sub_one_eq_one nl,sub_self,zero_mul]
  rw [pre,span,Nat.mul_comm q,blocks]
  simp_rw [seq,←sum_mul,←mul_sum,h,mul_zero]

theorem shift (n : ℕ) : pre f (n+span q) = pre f n := by
  have t (x : ℕ) : pre f x = ∑ i ∈ range x, f (1+i) := by
    rw [pre,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  rw [t,t,Nat.add_comm n,sum_range_add,←t,vanish nl hl seq,zero_add]
  apply sum_congr rfl
  intro i _
  rw [show 1+(span q+i) = 1+i+(q-1)*q by unfold span; ring,
    seq,ZMod.pow_card_sub_one_eq_one nl,mul_one]

theorem chop (n : ℕ) : pre f n = pre f (n%span q) := by
  have e (m j : ℕ) : pre f (m+j*span q)=pre f m := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.succ_mul,←Nat.add_assoc,shift nl hl seq,ih]
  conv_lhs => rw [←Nat.mod_add_div n (span q),Nat.mul_comm (span q)]
  exact e _ _

theorem weighted (n : ℕ) : first f n = first f (n%span q) := by
  apply chop nl hl
  intro i j
  rw [seq,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,add_zero,mul_assoc]

end Geometric

theorem cut_mod (nl : l≠0) (hl : l≠1) (a : ℕ) (d : ZMod q) (n : ℕ) :
    pre (row a l d) n = pre (row a l d) (n%span q) := by
  have e (k) : pre (row a l d) k = pre (series a l d) k -
      pre (fun i => series a l d (label q a i)) k := by
    rw [pre,pre,pre,←sum_sub_distrib]
    rfl
  rw [e,e,chop nl hl (series_step a l d),
    chop (f:=fun i => series a l d (label q a i)) (inv_ne_zero nl) (inv_ne_one.mpr hl) (reflected_step a nl d)]

theorem initial (nl : l≠0) (hl : l≠1)
    (h : Test p (row (p%span q) l d)) :
    first (row (p%span q) l d) ((p-1)%span q) = 0 := by
  let a := p%span q
  have e (k) : first (row a l d) k = first (series a l d) k -
      first (fun i => series a l d (label q a i)) k := by
    simp only [first,pre,row,mul_sub,sum_sub_distrib]
  have h1 := start h
  change first (row a l d) (p-1)=0 at h1
  rw [e,weighted nl hl (series_step a l d),
    weighted (f:=fun i => series a l d (label q a i)) (inv_ne_zero nl) (inv_ne_one.mpr hl) (reflected_step a nl d),←e] at h1
  exact h1

#print axioms initial
#print axioms cut_mod

end
end Proofs.Beal.VariableOrbitOddMomentBlock
