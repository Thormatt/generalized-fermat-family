module

public import Proofs.Beal.VariableOrbitJacobiMixed
public import Proofs.Beal.VariableOrbitJacobiInterface
import Mathlib.Tactic

/-! # Sum the mixed Jacobi relations over every second character -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiTotal
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open NumberField VariableClassAction
open VariableOrbitRaySlopeCharacter (aut root)
variable {p q : ℕ} [hp : Fact p.Prime]
local notation "U" => (ZMod p)ˣ
open VariableOrbitJacobiMixed (lower)

theorem count (i : U) :
    (univ.filter (fun k : U => i ∈ lower k)).card = p-1-(i:ZMod p).val := by
  have e : (univ.filter (fun k : U => i ∈ lower k)).card =
      (Ico 1 (p-(i:ZMod p).val)).card := by
    apply card_bij (fun k _ => ((k*i:U):ZMod p).val)
    · intro k hk
      have h := (VariableOrbitJacobiMixed.mem k i).mp (mem_filter.mp hk).2
      have pos := ZMod.val_pos.mpr (Units.ne_zero (k*i))
      rw [mem_Ico]
      omega
    · intro j _ k _ eq
      exact mul_right_cancel (Units.ext (ZMod.val_injective p eq))
    · intro n hn
      rw [mem_Ico] at hn
      have lt : n<p := by omega
      let x : U := Units.mk0 (n:ZMod p)
        ((ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt hn.1 lt))
      have eq : (((x/i)*i:U):ZMod p).val=n := by
        rw [div_mul_cancel]
        exact (ZMod.val_natCast p n).trans (Nat.mod_eq_of_lt lt)
      refine ⟨x/i,mem_filter.mpr ⟨mem_univ _,?_⟩,eq⟩
      rw [VariableOrbitJacobiMixed.mem,eq]
      omega
  rw [e,Nat.card_Ico]
  omega

theorem empty : lower (-1:U) = ∅ := by
  ext i
  let _ : NeZero (i:ZMod p) := ⟨i.ne_zero⟩
  have := (i:ZMod p).val_lt
  rw [VariableOrbitJacobiMixed.mem,neg_one_mul,Units.val_neg,
    ZMod.val_neg_of_ne_zero (i:ZMod p)]
  simp only [Finset.notMem_empty,iff_false]
  omega

variable {G : Type*} [CommGroup G]
theorem total (f : U → G)
    (rows : ∀ k : U, k≠ -1 → ∏ i ∈ lower k, f i=1) :
    ∏ i : U, f i^(p-1-(i:ZMod p).val) = 1 := by
  have row (k : U) : ∏ i ∈ lower k, f i=1 := by
    by_cases h : k= -1
    · rw [h,empty,prod_empty]
    exact rows k h
  calc
    _ = ∏ i : U, ∏ k ∈ univ.filter (fun k : U => i ∈ lower k), f i := by
      simp_rw [prod_const,count]
    _ = ∏ k : U, ∏ i ∈ lower k, f i := by
      simp_rw [prod_filter]
      rw [prod_comm]
      refine prod_congr rfl (fun k _ => ?_)
      rw [←prod_filter,filter_mem_eq_inter,univ_inter]
    _ = 1 := by simp only [row,prod_const_one]

theorem weighted (f : U → G) (base : ∏ i : U, f i=1)
    (rows : ∀ k : U, k≠ -1 → ∏ i ∈ lower k, f i=1) :
    ∏ i : U, f i^(i:ZMod p).val=1 := by
  have e (i : U) : f i^(p-1-(i:ZMod p).val) * f i^(i:ZMod p).val = f i^(p-1) := by
    rw [←pow_add,Nat.sub_add_cancel (Nat.le_sub_one_of_lt (i:ZMod p).val_lt)]
  rw [←one_mul (∏ i : U, f i^(i:ZMod p).val),←total f rows,←prod_mul_distrib]
  simp_rw [e,prod_pow,base,one_pow]
  exact (total f rows).symm

#print axioms count
#print axioms total
#print axioms weighted

end
end Proofs.Beal.VariableOrbitJacobiTotal
