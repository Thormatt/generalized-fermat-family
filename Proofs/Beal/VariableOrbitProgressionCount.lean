module

public import Proofs.Beal.VariableOrbitProgressionLifts
import all Proofs.Beal.VariableSlope
import Mathlib.Tactic

/-! # Count the residue classes supporting infinitely many candidates -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProgressionCount
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitProgressionExceptions (reduction)
open VariableOrbitProgressionLifts (Candidates)
variable {q : ℕ} [hq : Fact q.Prime]
local notation "R" => ZMod (q^2)
local notation "F" => (2:R)^(q-1)

def lifts (q : ℕ) [Fact q.Prime] : Finset (ZMod (q^2)) :=
  univ.filter (fun x => reduction q x= -1)

def point (i : ZMod q) : R := (q:R)*i.val-1

theorem injective : Function.Injective (point (q:=q)) := by
  intro i j e
  have ne : (q:R)*((i.val:R)-j.val)=0 := by
    rw [mul_sub,sub_eq_zero]
    exact sub_left_inj.mp e
  have red : reduction q ((i.val:R)-j.val)=0 := VariableSlope.red_zero.mp ne
  rwa [map_sub,map_natCast,map_natCast,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,
    sub_eq_zero] at red

theorem image : lifts q=univ.image (point (q:=q)) := by
  ext x
  simp only [lifts,mem_filter,mem_univ,true_and,mem_image]
  constructor
  · intro hx
    obtain ⟨n,hn⟩ := ZMod.natCast_zmod_surjective (x+1)
    have d : q ∣ n := by
      rw [←ZMod.natCast_eq_zero_iff,←map_natCast (reduction q),hn,map_add,hx,map_one,neg_add_cancel]
    obtain ⟨m,rfl⟩ := d
    refine ⟨(m:ZMod q),?_⟩
    have eq : (q:R)*((((m:ZMod q).val):R)-m)=0 := by
      apply VariableSlope.red_zero.mpr
      rw [map_sub,map_natCast,map_natCast,ZMod.natCast_zmod_val,sub_self]
    rw [mul_sub,sub_eq_zero] at eq
    rw [point,eq,←Nat.cast_mul,hn,add_sub_cancel_right]
  rintro ⟨i,rfl⟩
  rw [point,map_sub,map_mul,map_natCast,ZMod.natCast_self,zero_mul,map_one,zero_sub]

theorem count : (lifts q).card=q := by
  rw [image,card_image_of_injective _ injective,card_univ,ZMod.card]

theorem distinct (large : 2<q) (nw : F≠1) : -(F^2)≠ -1 := by
  intro h
  have pow : F^q=1 := by rw [pow_right_comm];exact VariableSlope.qth (VariableSlope.two_red large)
  have d := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (neg_inj.mp h))
    (orderOf_dvd_of_pow_eq_one pow)
  rw [(Nat.coprime_two_left.mpr (hq.out.odd_of_ne_two large.ne')).gcd_eq_one] at d
  exact nw (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one d))

open scoped Classical in
theorem classes (large : 5≤q) :
    ((lifts q).filter (fun x => (Candidates q x).Infinite)).card =
      if F=1 then 0 else q-2 := by
  have big : 2<q := by omega
  have eq : (lifts q).filter (fun x => (Candidates q x).Infinite) =
      if F=1 then ∅ else ((lifts q).erase (-1)).erase (-(F^2)) := by
    ext x
    by_cases h : x ∈ lifts q
    · have red := (mem_filter.mp h).2
      rw [mem_filter,VariableOrbitProgressionLifts.infinite_iff large red]
      split <;> simp [*,and_comm]
    split <;> simp [h]
  rw [eq]
  split
  · exact card_empty
  next nw =>
    have a : (-1:R) ∈ lifts q := by simp [lifts]
    have b : -(F^2) ∈ lifts q := by
      have x : reduction q 2 ≠ 0 := VariableSlope.two_red big
      rw [lifts,mem_filter]
      exact ⟨mem_univ _,by rw [map_neg,map_pow,map_pow,ZMod.pow_card_sub_one_eq_one x,one_pow]⟩
    rw [card_erase_of_mem (mem_erase.mpr ⟨distinct big nw,b⟩),card_erase_of_mem a,count]
    omega

#print axioms count
#print axioms distinct
#print axioms classes

end
end Proofs.Beal.VariableOrbitProgressionCount
