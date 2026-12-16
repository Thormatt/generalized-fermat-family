module

public import Proofs.Beal.VariableOrbitChainFamily
import Mathlib.Tactic

/-! # Counting all reciprocal lifts admitting linked prime candidates -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitChainLifts
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitProgressionCount (lifts distinct count)
open VariableOrbitProgressionExceptions (reduction)
open VariableOrbitChainProgression (Family)
variable {q : ℕ} [hq : Fact q.Prime]
local notation "Q" => ZMod (q^2)
local notation "F" => (2:ZMod (q^2))^(q-1)

def allowed (q : ℕ) [Fact q.Prime] : Finset (ZMod (q^2)) :=
  ((lifts q).erase (-1)).erase (-(((2:ZMod (q^2))^(q-1))^2))

theorem mem (x : Q) : x ∈ allowed q ↔
    reduction q x= -1 ∧ x≠ -1 ∧ x≠ -(F^2) := by
  simp [allowed,lifts,and_comm,and_left_comm,and_assoc]

theorem classes (large : 7≤q) :
    (allowed q).card = if F=1 then q-1 else q-2 := by
  have big : 2<q := by omega
  have a : (-1:Q) ∈ lifts q := by simp [lifts]
  have b : -(F^2) ∈ lifts q := by
    have x : reduction q 2 ≠ 0 := by
      rw [map_ofNat,←Nat.cast_two,Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) big
    rw [lifts,mem_filter]
    exact ⟨mem_univ _,by rw [map_neg,map_pow,map_pow,ZMod.pow_card_sub_one_eq_one x,one_pow]⟩
  rw [allowed]
  split
  next yes => rw [yes,one_pow,erase_eq_of_notMem (notMem_erase _ _),card_erase_of_mem a,count]
  next nw =>
    rw [card_erase_of_mem (mem_erase.mpr ⟨distinct big nw,b⟩),card_erase_of_mem a,count]
    omega

theorem available (large : 7≤q) : (allowed q).Nonempty := by
  rw [←card_pos,classes large]
  split <;> omega

theorem infinite (large : 7≤q) {x : Q} (hx : x ∈ allowed q) :
    {b : ℕ | b.Prime ∧ Family q b x}.Infinite :=
  VariableOrbitChainProgression.infinite large ((mem x).mp hx).1

#print axioms mem
#print axioms classes
#print axioms available
#print axioms infinite

end
end Proofs.Beal.VariableOrbitChainLifts
