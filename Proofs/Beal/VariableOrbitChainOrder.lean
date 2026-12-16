module

public import Proofs.Beal.VariableOrbitPrimeSigns
import Mathlib.Tactic

/-! # Automatic Frobenius orders from linked prime shapes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitChainOrder
noncomputable section
set_option maxHeartbeats 1800000

variable {p q r s : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    [hr : Fact r.Prime] [hs : Fact s.Prime] (shape : p=2*r+1)

include shape in
omit hp hr in
theorem minus (big : 7≤q) (cls : (p:ZMod q)= -1) : (r:ZMod q)= -1 := by
  rw [shape,Nat.cast_add,Nat.cast_mul,Nat.cast_two,Nat.cast_one] at cls
  have nt : (2:ZMod q)≠0 := by
    rw [←Nat.cast_two,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  apply mul_left_cancel₀ nt
  linear_combination cls

include shape in
omit hp in
theorem lower (big : 7≤q) (cls : (p:ZMod q)= -1) : q+1<r := by
  have red := minus shape big cls
  have d : q∣r+1 := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,red,neg_add_cancel]
  have le := Nat.le_of_dvd (by omega) d
  obtain ⟨u,a⟩ := hr.out.odd_of_ne_two (by omega)
  obtain ⟨v,b⟩ := hq.out.odd_of_ne_two (by omega)
  obtain ⟨k,e⟩ := d
  have : 2≤k := by
    by_contra! h
    interval_cases k <;> simp only [mul_zero,mul_one] at e <;> omega
  have := Nat.mul_le_mul_left q this
  omega

include shape in
omit hp in
theorem fourth (big : 7≤q) (cls : (p:ZMod q)= -1) : (q:ZMod r)^4≠1 := by
  intro e
  have large := lower shape big cls
  have a : ((q:ZMod r)^2)^2=1^2 := by rw [←pow_mul,one_pow];exact e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp a with h|h
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (q:ZMod r)^2=1^2 by rw [h,one_pow]) with w|w
    · have := congrArg ZMod.val w
      rw [ZMod.val_natCast_of_lt (by omega : q<r),ZMod.val_one] at this
      omega
    · have d : r∣q+1 := by
        rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,w,neg_add_cancel]
      exact Nat.not_dvd_of_pos_of_lt (by omega) large d
  have d : r∣q^2+1 := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one,h,neg_add_cancel]
  obtain ⟨k,eq⟩ := d
  have lt : k<q := by
    by_contra! t
    have := Nat.mul_le_mul_left r t
    nlinarith
  have red := congrArg (Nat.cast (R:=ZMod q)) eq
  rw [Nat.cast_add,Nat.cast_pow,ZMod.natCast_self,zero_pow (by decide : 2≠0),
    zero_add,Nat.cast_one,Nat.cast_mul,minus shape big cls,neg_one_mul] at red
  have val := congrArg ZMod.val (neg_eq_iff_eq_neg.mpr red)
  rw [ZMod.val_natCast_of_lt lt,ZMod.val_neg_of_ne_zero,ZMod.val_one] at val
  have e2 : k∣2 := by
    have formula : q^2+1=(q+1)*k+2 := by
      have vk : q=k+1 := by omega
      rw [vk];ring
    rw [formula] at eq
    exact (Nat.dvd_add_right (dvd_mul_left k (q+1))).mp (by rw [eq];exact dvd_mul_left _ _)
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) e2

include shape
omit hp in
theorem full_auto (link : r=4*s+1) (big : 7≤q)
    (m : q%4=3) (cls : (p:ZMod q)= -1) : orderOf (q:ZMod r)=r-1 := by
  have red := minus shape big cls
  have large := lower shape big cls
  have a : legendreSym r q= -1 := by
    rw [←legendreSym.quadratic_reciprocity_one_mod_four (show r%4=1 by omega)
      (by omega : q≠2),legendreSym,Int.cast_natCast,red]
    have l := legendreSym.at_neg_one (p:=q) (by omega)
    rw [ZMod.χ₄_nat_three_mod_four m,legendreSym,Int.cast_neg,Int.cast_one] at l
    exact l
  have z : (q:ZMod r)^(2*s)= -1 := by
    have e := legendreSym.eq_pow r (q:ℕ)
    rw [a,Int.cast_neg,Int.cast_one,Int.cast_natCast,show r/2=2*s by omega] at e
    exact e.symm
  have all : (q:ZMod r)^(4*s)=1 := by
    rw [show 4*s=2*s*2 by omega,pow_mul,z,neg_one_sq]
  have ord : orderOf ((q:ZMod r)^4)=s :=
    orderOf_eq_prime (by rw [←pow_mul,all]) (fourth shape big cls)
  have d : s∣orderOf (q:ZMod r) := by
    rw [←ord]
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_right_comm,pow_orderOf_eq_one,one_pow]
  obtain ⟨k,ek⟩ := d
  have dk := orderOf_dvd_of_pow_eq_one all
  rw [ek,mul_comm 4 s] at dk
  have div := (Nat.mul_dvd_mul_iff_left hs.out.pos).mp dk
  have e4 : k∣2 ∨ k=4 := by
    have := Nat.le_of_dvd (by decide : 0<4) div
    interval_cases k <;> revert div <;> decide
  rcases e4 with h|h
  · have v : orderOf (q:ZMod r) ∣ 2*s := by
      rw [ek,mul_comm 2 s]
      exact Nat.mul_dvd_mul_left s h
    have u : (q:ZMod r)^(2*s)=1 := by
      obtain ⟨b,e⟩ := v
      rw [e,pow_mul,pow_orderOf_eq_one,one_pow]
    have nz : (2:ZMod r)=0 := by linear_combination z-u
    rw [←Nat.cast_two,ZMod.natCast_eq_zero_iff] at nz
    exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega) nz).elim
  · rw [ek,h]
    omega

omit hp in
theorem full (link : r=4*s+1) (_large : q^2+1<r) (big : 7≤q)
    (m : q%4=3) (cls : (p:ZMod q)= -1) : orderOf (q:ZMod r)=r-1 :=
  full_auto shape link big m cls

omit hp in
theorem half (link : r=2*s+1) (large : q<r) (big : 7≤q)
    (cls : (p:ZMod q)= -1) : orderOf (q:ZMod r)=(r-1)/2 := by
  have red := minus shape big cls
  have mod : r%4=3 := by
    obtain ⟨k,e⟩ := hs.out.odd_of_ne_two (by omega)
    omega
  have a := legendreSym.eq_pow r (q:ℕ)
  rw [VariableOrbitPrimeSigns.flip (l:=q) mod (by omega),
    legendreSym,Int.cast_neg,Int.cast_natCast,red,neg_neg,map_one,Int.cast_one,
    Int.cast_natCast,show r/2=s by omega] at a
  rw [show (r-1)/2=s by omega]
  apply orderOf_eq_prime a.symm
  intro eq
  have := congrArg ZMod.val eq
  rw [ZMod.val_natCast_of_lt large,ZMod.val_one] at this
  omega

omit hp in
theorem half_auto (link : r=2*s+1) (big : 7≤q) (cls : (p:ZMod q)= -1) :
    orderOf (q:ZMod r)=(r-1)/2 :=
  half shape link (by have := lower shape big cls;omega) big cls

#print axioms full_auto
#print axioms half_auto
#print axioms full
#print axioms half

end
end Proofs.Beal.VariableOrbitChainOrder
