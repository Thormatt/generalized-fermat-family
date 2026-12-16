module

public import Proofs.Beal.VariableOrbitSweepTwoLaws
public import Proofs.Beal.VariableOrbitSweepEight
public import Proofs.Beal.VariableOrbitSweepEighteen
public import Proofs.Beal.VariableOrbitSweepEleven
public import Proofs.Beal.VariableOrbitSweepFifteen
public import Proofs.Beal.VariableOrbitSweepFive
public import Proofs.Beal.VariableOrbitSweepFour
public import Proofs.Beal.VariableOrbitSweepFourteen
public import Proofs.Beal.VariableOrbitSweepNine
public import Proofs.Beal.VariableOrbitSweepNineteen
public import Proofs.Beal.VariableOrbitSweepOne
public import Proofs.Beal.VariableOrbitSweepSeven
public import Proofs.Beal.VariableOrbitSweepSeventeen
public import Proofs.Beal.VariableOrbitSweepSix
public import Proofs.Beal.VariableOrbitSweepSixteen
public import Proofs.Beal.VariableOrbitSweepTen
public import Proofs.Beal.VariableOrbitSweepThirteen
public import Proofs.Beal.VariableOrbitSweepThirty
public import Proofs.Beal.VariableOrbitSweepThirtyOne
public import Proofs.Beal.VariableOrbitSweepThree
public import Proofs.Beal.VariableOrbitSweepTwelve
public import Proofs.Beal.VariableOrbitSweepTwenty
public import Proofs.Beal.VariableOrbitSweepTwentyEight
public import Proofs.Beal.VariableOrbitSweepTwentyFive
public import Proofs.Beal.VariableOrbitSweepTwentyFour
public import Proofs.Beal.VariableOrbitSweepTwentyNine
public import Proofs.Beal.VariableOrbitSweepTwentyOne
public import Proofs.Beal.VariableOrbitSweepTwentySeven
public import Proofs.Beal.VariableOrbitSweepTwentySix
public import Proofs.Beal.VariableOrbitSweepTwentyThree
public import Proofs.Beal.VariableOrbitSweepTwentyTwo
public import Proofs.Beal.VariableOrbitSweepTwo
import Mathlib.Tactic

/-! # The 242 named sweep certificates under the two unramified laws

The prime indices come directly from the types of the named certificates.
All 242 yield the integer exclusion and the raw polynomial gcd equality.
The shifted criterion covers 236 and
its order condition fails precisely at the six pairs displayed in `six`. -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSweepTransfer
noncomputable section

set_option maxHeartbeats 2200000
set_option maxRecDepth 8500

open VariableOrbitCompositeFamily (Tests)
open VariableOrbitShiftChecklist (Range)
open VariableOrbitShiftGCD (Pass)
open VariableOrbitRayAuxArtin (Laws)
open VariableMultiples (Excluded)

def Checked (z : ℕ × ℕ) : Prop :=
  ∃ (_ : Fact z.1.Prime) (_ : Fact z.2.Prime), Tests z.1 z.2

def entry {p q : ℕ} {hp : Fact p.Prime} {hq : Fact q.Prime}
    (e : @Tests p q hp hq) : {z : ℕ × ℕ // Checked z} :=
  ⟨(p,q),hp,hq,e⟩

section
open VariableOrbitSweepEight
open VariableOrbitSweepEighteen
open VariableOrbitSweepEleven
open VariableOrbitSweepFifteen
open VariableOrbitSweepFive
open VariableOrbitSweepFour
open VariableOrbitSweepFourteen
open VariableOrbitSweepNine
open VariableOrbitSweepNineteen
open VariableOrbitSweepOne
open VariableOrbitSweepSeven
open VariableOrbitSweepSeventeen
open VariableOrbitSweepSix
open VariableOrbitSweepSixteen
open VariableOrbitSweepTen
open VariableOrbitSweepThirteen
open VariableOrbitSweepThirty
open VariableOrbitSweepThirtyOne
open VariableOrbitSweepThree
open VariableOrbitSweepTwelve
open VariableOrbitSweepTwenty
open VariableOrbitSweepTwentyEight
open VariableOrbitSweepTwentyFive
open VariableOrbitSweepTwentyFour
open VariableOrbitSweepTwentyNine
open VariableOrbitSweepTwentyOne
open VariableOrbitSweepTwentySeven
open VariableOrbitSweepTwentySix
open VariableOrbitSweepTwentyThree
open VariableOrbitSweepTwentyTwo
open VariableOrbitSweepTwo

def named : List {z : ℕ × ℕ // Checked z} := [
  entry P17Q103.tests, entry P17Q137.tests, entry P19Q7.tests, entry P19Q17.tests,
  entry P19Q23.tests, entry P19Q47.tests, entry P19Q61.tests, entry P19Q83.tests,
  entry P19Q101.tests, entry P23Q13.tests, entry P23Q29.tests, entry P23Q31.tests,
  entry P23Q47.tests, entry P23Q59.tests, entry P23Q73.tests, entry P23Q101.tests,
  entry P23Q127.tests, entry P23Q131.tests, entry P23Q139.tests, entry P23Q151.tests,
  entry P23Q167.tests, entry P23Q179.tests, entry P23Q197.tests, entry P29Q23.tests,
  entry P29Q53.tests, entry P29Q83.tests, entry P29Q103.tests, entry P29Q107.tests,
  entry P29Q139.tests, entry P29Q199.tests, entry P31Q7.tests, entry P31Q47.tests,
  entry P31Q59.tests, entry P31Q109.tests, entry P31Q113.tests, entry P31Q157.tests,
  entry P31Q173.tests, entry P37Q47.tests, entry P37Q71.tests, entry P37Q107.tests,
  entry P37Q149.tests, entry P41Q37.tests, entry P41Q59.tests, entry P41Q139.tests,
  entry P43Q11.tests, entry P43Q17.tests, entry P43Q23.tests, entry P43Q41.tests,
  entry P43Q47.tests, entry P43Q101.tests, entry P47Q7.tests, entry P47Q17.tests,
  entry P47Q37.tests, entry P47Q53.tests, entry P47Q61.tests, entry P47Q83.tests,
  entry P47Q89.tests, entry P47Q97.tests, entry P47Q101.tests, entry P47Q103.tests,
  entry P47Q131.tests, entry P47Q149.tests, entry P47Q173.tests, entry P47Q191.tests,
  entry P53Q47.tests, entry P53Q89.tests, entry P53Q107.tests, entry P59Q7.tests,
  entry P59Q17.tests, entry P59Q41.tests, entry P59Q71.tests, entry P59Q79.tests,
  entry P59Q107.tests, entry P59Q137.tests, entry P59Q181.tests, entry P59Q193.tests,
  entry P61Q47.tests, entry P61Q83.tests, entry P61Q103.tests, entry P61Q137.tests,
  entry P61Q179.tests, entry P61Q199.tests, entry P67Q17.tests, entry P67Q29.tests,
  entry P67Q71.tests, entry P67Q103.tests, entry P67Q131.tests, entry P67Q167.tests,
  entry P71Q37.tests, entry P71Q73.tests, entry P71Q79.tests, entry P71Q83.tests,
  entry P71Q151.tests, entry P71Q157.tests, entry P71Q167.tests, entry P71Q179.tests,
  entry P71Q199.tests, entry P79Q11.tests, entry P79Q73.tests, entry P79Q83.tests,
  entry P79Q89.tests, entry P79Q101.tests, entry P79Q179.tests, entry P83Q7.tests,
  entry P83Q11.tests, entry P83Q17.tests, entry P83Q23.tests, entry P83Q29.tests,
  entry P83Q61.tests, entry P83Q131.tests, entry P83Q191.tests, entry P83Q199.tests,
  entry P89Q67.tests, entry P89Q167.tests, entry P97Q61.tests, entry P101Q19.tests,
  entry P101Q71.tests, entry P101Q79.tests, entry P101Q179.tests, entry P101Q193.tests,
  entry P103Q23.tests, entry P103Q29.tests, entry P103Q41.tests, entry P103Q59.tests,
  entry P103Q61.tests, entry P103Q83.tests, entry P103Q131.tests, entry P103Q149.tests,
  entry P103Q167.tests, entry P107Q11.tests, entry P107Q13.tests, entry P107Q19.tests,
  entry P107Q37.tests, entry P107Q41.tests, entry P107Q47.tests, entry P107Q61.tests,
  entry P107Q79.tests, entry P107Q83.tests, entry P107Q101.tests, entry P107Q149.tests,
  entry P107Q151.tests, entry P107Q163.tests, entry P107Q199.tests, entry P109Q7.tests,
  entry P109Q131.tests, entry P113Q109.tests, entry P127Q17.tests, entry P127Q41.tests,
  entry P127Q47.tests, entry P127Q149.tests, entry P127Q179.tests, entry P127Q191.tests,
  entry P131Q43.tests, entry P131Q59.tests, entry P131Q89.tests, entry P131Q107.tests,
  entry P131Q109.tests, entry P131Q113.tests, entry P131Q179.tests, entry P131Q191.tests,
  entry P137Q59.tests, entry P137Q197.tests, entry P139Q7.tests, entry P139Q41.tests,
  entry P139Q71.tests, entry P139Q89.tests, entry P139Q107.tests, entry P139Q131.tests,
  entry P139Q137.tests, entry P139Q163.tests, entry P139Q167.tests, entry P139Q173.tests,
  entry P139Q181.tests, entry P139Q191.tests, entry P139Q193.tests, entry P149Q19.tests,
  entry P149Q31.tests, entry P149Q67.tests, entry P149Q107.tests, entry P149Q127.tests,
  entry P151Q17.tests, entry P151Q43.tests, entry P151Q47.tests, entry P151Q59.tests,
  entry P151Q103.tests, entry P151Q137.tests, entry P151Q173.tests, entry P157Q17.tests,
  entry P157Q47.tests, entry P157Q67.tests, entry P157Q71.tests, entry P157Q113.tests,
  entry P163Q43.tests, entry P163Q53.tests, entry P163Q71.tests, entry P163Q113.tests,
  entry P163Q151.tests, entry P163Q167.tests, entry P163Q197.tests, entry P167Q7.tests,
  entry P167Q19.tests, entry P167Q29.tests, entry P167Q31.tests, entry P167Q61.tests,
  entry P167Q89.tests, entry P167Q107.tests, entry P167Q137.tests, entry P167Q157.tests,
  entry P167Q173.tests, entry P167Q181.tests, entry P167Q199.tests, entry P173Q23.tests,
  entry P173Q47.tests, entry P173Q83.tests, entry P173Q139.tests, entry P173Q179.tests,
  entry P179Q13.tests, entry P179Q29.tests, entry P179Q43.tests, entry P179Q47.tests,
  entry P179Q61.tests, entry P179Q67.tests, entry P179Q139.tests, entry P179Q149.tests,
  entry P179Q151.tests, entry P179Q191.tests, entry P179Q193.tests, entry P179Q199.tests,
  entry P181Q43.tests, entry P181Q59.tests, entry P191Q23.tests, entry P191Q79.tests,
  entry P191Q193.tests, entry P191Q199.tests, entry P197Q23.tests, entry P197Q37.tests,
  entry P197Q59.tests, entry P197Q191.tests, entry P199Q29.tests, entry P199Q47.tests,
  entry P199Q151.tests, entry P199Q193.tests]

end

def rows : List (ℕ × ℕ) := named.map Subtype.val

def pairs : Finset (ℕ × ℕ) := rows.toFinset

def exceptions : Finset (ℕ × ℕ) :=
  (rows.filter fun x => decide (x.2 % x.1 = 1)).toFinset

def shifted : Finset (ℕ × ℕ) := pairs \ exceptions

theorem six : exceptions =
    {(17,103), (17,137), (23,47), (23,139), (37,149), (53,107)} := by
  have h : rows.filter (fun x => decide (x.2 % x.1 = 1)) =
      [(17,103), (17,137), (23,47), (23,139), (37,149), (53,107)] := by decide +kernel
  rw [exceptions,h]
  decide +kernel

theorem count : pairs.card = 242 := by
  have inc : (rows.map (fun x => 256 * x.1 + x.2)).IsChain (· < ·) := by decide +kernel
  have nd : rows.Nodup := List.Nodup.of_map _ (List.isChain_iff_pairwise.mp inc).nodup
  rw [pairs,List.toFinset_card_of_nodup nd]
  decide +kernel

theorem count_six : exceptions.card = 6 := by rw [six]; decide +kernel

theorem count_shifted : shifted.card = 236 := by
  have sub : exceptions ⊆ pairs := by
    intro z h
    simp only [exceptions,List.mem_toFinset,List.mem_filter] at h
    exact List.mem_toFinset.mpr h.1
  rw [shifted,Finset.card_sdiff_of_subset sub,count,count_six]

variable {p q : ℕ}

theorem certified (mem : (p,q) ∈ pairs) :
    ∃ (_ : Fact p.Prime) (_ : Fact q.Prime), 7 ≤ p ∧ 7 ≤ q ∧ Tests p q := by
  have bounds : rows.all (fun x => decide (7 ≤ x.1 ∧ 7 ≤ x.2)) = true := by decide +kernel
  have m : (p,q) ∈ rows := List.mem_toFinset.mp mem
  have low : 7 ≤ p ∧ 7 ≤ q := of_decide_eq_true (List.all_eq_true.mp bounds _ m)
  obtain ⟨w,_,eq⟩ := List.mem_map.mp m
  have h : Checked (p,q) := by rw [← eq]; exact w.property
  obtain ⟨hp,hq,t⟩ := h
  exact ⟨hp,hq,low.1,low.2,t⟩

theorem integer (laws : Laws) (mem : (p,q) ∈ pairs) : Excluded p q := by
  obtain ⟨hp,hq,_,_,test⟩ := certified mem
  exact VariableOrbitSweepTwoLaws.integer laws test

theorem order_one (mem : (p,q) ∈ pairs) :
    orderOf (q : ZMod p) = 1 ↔ (p,q) ∈ exceptions := by
  obtain ⟨hp,_,_,_,_⟩ := certified mem
  have m : (p,q) ∈ rows := List.mem_toFinset.mp mem
  rw [orderOf_eq_one_iff,← Nat.cast_one (R := ZMod p),ZMod.natCast_eq_natCast_iff]
  simp only [Nat.ModEq,Nat.mod_eq_of_lt hp.out.one_lt,exceptions,List.mem_toFinset,
    List.mem_filter,m,true_and,decide_eq_true_eq]

/-- The raw gcd equality also holds at the six split pairs. -/
theorem raw (mem : (p,q) ∈ pairs) :
    ∃ (_ : Fact p.Prime) (_ : Fact q.Prime), Pass p q := by
  obtain ⟨hp,hq,_,_,test⟩ := certified mem
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hg
  refine ⟨hp,hq,g,?_⟩
  rw [normalize_eq_one,EuclideanDomain.gcd_isUnit_iff,
    VariableOrbitUniversalJoin.criterion test.common.range test.common.odd g]
  exact ⟨⟨hg,VariableOrbitSweepPass.linear test⟩,test.common.visible⟩

theorem exact_pass [Fact p.Prime] [Fact q.Prime] (mem : (p,q) ∈ pairs) :
    (p,q) ∈ shifted ↔ Range p q ∧ Pass p q := by
  obtain ⟨_,_,left,right,test⟩ := certified mem
  rw [VariableOrbitSweepPass.criterion test,shifted,Finset.mem_sdiff,← order_one mem,
    Ne,orderOf_eq_one_iff]
  simp only [mem,left,right,true_and]

theorem pass (mem : (p,q) ∈ shifted) :
    ∃ (_ : Fact p.Prime) (_ : Fact q.Prime), Range p q ∧ Pass p q := by
  have m := (Finset.mem_sdiff.mp mem).1
  obtain ⟨hp,hq,_,_,_⟩ := certified m
  exact ⟨hp,hq,(exact_pass m).mp mem⟩

theorem transfer (laws : Laws) :
    pairs.card = 242 ∧ shifted.card = 236 ∧ exceptions.card = 6 ∧
    (∀ z ∈ pairs, Excluded z.1 z.2) ∧
    (∀ z ∈ pairs, orderOf (z.2 : ZMod z.1) = 1 ↔ z ∈ exceptions) ∧
    ∀ z ∈ shifted, ∃ (_ : Fact z.1.Prime) (_ : Fact z.2.Prime), Range z.1 z.2 ∧ Pass z.1 z.2 :=
  ⟨count,count_shifted,count_six,fun _ => integer laws,fun _ => order_one,fun _ => pass⟩

#print axioms six
#print axioms raw
#print axioms exact_pass
#print axioms transfer

end
end Proofs.Beal.VariableOrbitSweepTransfer
