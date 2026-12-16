module

public import Proofs.Beal.VariableOrbitSlopeIdentity
public import Proofs.Beal.VariableOrbitSlopeLength
import all Proofs.Beal.VariableOrbitSweepSlopeLift
import Mathlib.Tactic

/-! # A uniform sufficient size bound for the prime-order slope condition

In the range p<q, the bound implies a stronger conclusion than Sound.
Only the divisibility of the normalized cross product is used, with no
homogeneous condition and no enumeration of residues.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSlopeBound
open Polynomial VariableSlope VariableCrossBuckets VariableAwaySlope
open VariableOrbitSlopeRanges (Window)
open VariableOrbitSlopeLength (Enough exists_window uniform)
open VariableOrbitSlopeQuotient (π)
noncomputable section
set_option maxHeartbeats 1150000

variable {p q a d c : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "R" => ZMod (q^2)

theorem unique (ne : q≠p) (po : Odd p) {t u : R}
    (hd : cyclotomic p R ∣ crossDifference q 1 t)
    (eq : π q t=π q u) (zero : crossDifference q 1 u=0) : t=u := by
  have hu : cyclotomic p R ∣ crossDifference q 1 u := by rw [zero]; exact dvd_zero _
  have h := VariableOrbitSweepSlopeLift.difference ne po (t:=t) (u:=u) eq
  rw [bucket_zero ne hd,bucket_zero ne hu,sub_self,eq_comm,sub_eq_zero] at h
  exact h

theorem interval (po : Odd p) (odd : Odd q) (lt : p<q)
    (w : Window p q a d c) {t : R} (hd : cyclotomic p R ∣ crossDifference q 1 t) :
    t=0 ∨ t=1 ∨ 1+t=0 := by
  have ne := lt.ne.symm
  by_cases zero : π q t=0
  · left
    refine unique ne po hd (zero.trans (map_zero _).symm) ?_
    simp [crossDifference]
  right
  have e := VariableOrbitSlopeIdentity.square w po odd zero lt hd
  rw [show (1:ZMod q)=(1:ZMod q)^2 by simp,sq_eq_sq_iff_eq_or_eq_neg] at e
  rcases e with e|e
  · left
    exact unique ne po hd (e.trans (map_one _).symm) (by simp [crossDifference])
  right
  rw [add_eq_zero_iff_eq_neg']
  refine unique ne po hd (by rw [map_neg,map_one,e]) ?_
  rw [crossDifference,map_neg,map_one,one_mul,one_mul,
    show (-1:R[X])+X = -(1 + -1 * X) by ring,
    show (-1:R[X])+X^q = -(1 + -1 * X^q) by ring,odd.neg_pow]
  ring

theorem columns (po : Odd p) (odd : Odd q) (lt : p<q) (ok : Enough p (q/p) (q%p)) :
    Normalized p q := by
  obtain ⟨_,_,_,w⟩ := exists_window hp.out.pos lt.le ok
  exact fun _ hd _ => interval po odd lt w hd

theorem normalized (po : Odd p) (odd : Odd q) (lt : p<q) (size : 12*(q/p)+9≤p) :
    Normalized p q := columns po odd lt (uniform size)

theorem sound (ne : q≠p) (po : Odd p) (odd : Odd q) (size : 12*(q/p)+9≤p) :
    Sound p q := by
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact VariableAwaySlope.of_lt (by have := hq.out.odd_iff.mp odd; have := hq.out.two_le;omega) lt
  exact VariableAwaySlope.sound (normalized po odd lt size) odd

theorem quadratic (ne : q≠p) (po : Odd p) (odd : Odd q) (size : 12*q+9*p≤p^2) :
    Sound p q := by
  apply sound ne po odd
  apply le_of_mul_le_mul_right _ hp.out.pos
  rw [add_mul,mul_assoc,←sq]
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (Nat.div_mul_le_self q p)) _).trans size

#print axioms unique
#print axioms interval
#print axioms columns
#print axioms normalized
#print axioms sound
#print axioms quadratic

end
end Proofs.Beal.VariableOrbitSlopeBound
