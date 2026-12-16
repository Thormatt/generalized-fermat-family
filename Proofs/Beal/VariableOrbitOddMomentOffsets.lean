module

public import Proofs.Beal.VariableOrbitOddMomentGrid
import Mathlib.Tactic

/-! # The integral offset of a column away from zero -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentOffsets
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitOddMomentGrid
variable {q p H a m b : ℕ}

theorem up (hH : 0<H) (eq : p=H*a+1) :
    offset q true a m (b/H) b = p*b/(m*H) := by
  rw [mul_comm m H,←Nat.div_div_eq_div_mul,show p*b=b+H*(a*b) by rw [eq]; ring,
    Nat.add_mul_div_left _ _ hH,add_comm (b/H)]
  rfl

theorem pred {n d : ℕ} (pos : 0<d) (ne : ¬d∣n) : (n-1)/d=n/d := by
  have h : n/d*d<n :=
    (Nat.div_mul_le_self n d).lt_of_ne (fun e => ne ⟨n/d,by rw [mul_comm,e]⟩)
  apply Nat.div_eq_of_lt_le
  · omega
  have e := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (n/d))
  exact lt_of_le_of_lt (Nat.sub_le _ _) e

theorem carry (hH : 0<H) (hp : 0<p) (eq : p+1=H*a) (hb : 0<b) :
    (p*b-1)/H + (b/H+1) = a*b := by
  have e := congrArg (· * b) eq
  have l := Nat.div_mul_le_self b H
  have r := (Nat.div_lt_iff_lt_mul hH).mp (Nat.lt_succ_self (b/H))
  have z := Nat.div_mul_le_self (p*b-1) H
  have y := (Nat.div_lt_iff_lt_mul hH).mp (Nat.lt_succ_self ((p*b-1)/H))
  have t : p*b-1+1=p*b := Nat.sub_add_cancel (by exact Nat.mul_pos hp hb)
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt|lt
  · nlinarith [Nat.mul_le_mul_right H lt]
  nlinarith [Nat.mul_le_mul_right H lt]

theorem down (hH : 0<H) (hm : 0<m) (hp : 0<p) (eq : p+1=H*a)
    (cop : Nat.Coprime (m*H) p) (hb : 0<b) (bound : b<m*H) :
    offset q false a m (b/H) b = p*b/(m*H)+(q-1) := by
  have ne : ¬m*H∣p*b := fun h => Nat.not_dvd_of_pos_of_lt hb bound (cop.dvd_of_dvd_mul_left h)
  have c := carry hH hp eq hb
  rw [offset,ite_eq_right (by decide : ¬false=true)]
  rw [show a*b+m*(q-1)-(b/H+1)=(p*b-1)/H+m*(q-1) by
    conv_lhs => rw [←c,add_right_comm, Nat.add_sub_cancel],
    Nat.add_mul_div_left _ _ hm,Nat.div_div_eq_div_mul,mul_comm H m,pred (by positivity) ne]

#print axioms up
#print axioms down

end
end Proofs.Beal.VariableOrbitOddMomentOffsets
