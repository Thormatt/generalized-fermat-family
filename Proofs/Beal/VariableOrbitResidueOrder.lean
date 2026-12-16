module

public import Proofs.Beal.VariableOrbitResidueCount
import Mathlib.Tactic

/-! # Full order at a Sophie Germain chain from two quadratic signs -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitResidueOrder
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitResidueCount (Good)
variable {p q r s : ℕ} [hq : Fact q.Prime] [hr : Fact r.Prime] [hs : Fact s.Prime]
    (large : 7≤q) (signs : Good (-(p:ZMod q)))

omit hr hs in
theorem plus (ok : Good (-(p:ZMod q))) : legendreSym q (-(p:ℤ))=1 := by
  rw [legendreSym,Int.cast_neg,Int.cast_natCast]
  exact ok.2.1

include large signs

omit hs in
theorem minus (shape : p=2*r+1) (mod : r%4=3) : legendreSym r q= -1 := by
  have two : (2:ZMod q)≠0 := by
    rw [←Nat.cast_two,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have eq : -(p:ZMod q)+1=2* -(r:ZMod q) := by
    rw [shape,Nat.cast_add,Nat.cast_mul,Nat.cast_two,Nat.cast_one];ring
  have h := signs.2.2
  rw [eq,map_mul,←mul_assoc,←sq,quadraticChar_sq_one two,one_mul] at h
  rw [VariableOrbitPrimeSigns.flip mod (by omega),legendreSym,Int.cast_neg,Int.cast_natCast]
  exact h

theorem full (shape : p=2*r+1) (link : r=2*s+1) (lt : q+1<r) :
    orderOf (q:ZMod r)=r-1 := by
  have mod : r%4=3 := by
    obtain ⟨a,ha⟩ := hs.out.odd_of_ne_two (by omega);omega
  have eq := legendreSym.eq_pow r (q:ℕ)
  rw [minus large signs shape mod,Int.cast_neg,Int.cast_one,Int.cast_natCast,
    show r/2=s by omega] at eq
  have nz : (q:ZMod r)≠0 :=
    (ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt hq.out.pos (by omega))
  apply orderOf_eq_of_pow_and_pow_div_prime (ZMod.pow_card_sub_one_eq_one nz)
  intro l pr dv
  rw [show r-1=2*s by omega] at dv ⊢
  rcases pr.dvd_mul.mp dv with a|a
  · rw [(Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp a,Nat.mul_div_cancel_left _ (by decide),
      ←eq]
    intro bad
    have n : (2:ZMod r)=0 := by linear_combination -bad
    rw [←Nat.cast_two,ZMod.natCast_eq_zero_iff] at n
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) n
  rw [(Nat.prime_dvd_prime_iff_eq pr hs.out).mp a,Nat.mul_div_cancel _ hs.out.pos]
  intro bad
  rcases sq_eq_one_iff.mp bad with a|a
  · have h := congrArg ZMod.val a
    rw [ZMod.val_natCast_of_lt (by omega : q<r),ZMod.val_one] at h
    omega
  have z : r∣q+1 := by rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,a,neg_add_cancel]
  exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos q) lt z

#print axioms plus
#print axioms minus
#print axioms full

end
end Proofs.Beal.VariableOrbitResidueOrder
