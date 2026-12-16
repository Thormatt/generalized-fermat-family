module

public import Proofs.Beal.VariableOrbitUniversalPrimitive
public import Proofs.Beal.VariableOrbitRayUnitFold
import Mathlib.Tactic

/-! # Exchange the two periods to telescope every coefficient simultaneously -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitUniversalFold
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset VariableOrbitUniversalPrimitive
open scoped Fin.CommRing
open VariableFoldedMatrix (folded)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

theorem exchange (p q : ℕ) (g : ℕ → ℤ) :
    (∑ k ∈ range q, (g k-g (k+p))) = ∑ k ∈ range p, (g k-g (k+q)) := by
  have eq := sum_range_add g p q
  rw [Nat.add_comm p q,sum_range_add] at eq
  simp only [add_comm p,add_comm q] at eq
  rw [sum_sub_distrib,sum_sub_distrib]
  linear_combination eq

theorem bucket (j : Fin p) (f : ℕ → ℤ) :
    (∑ k ∈ range p, if j=Fin.ofNat p k then f k else 0)=f j.val := by
  rw [sum_eq_single j.val]
  · rw [ite_eq_left (Fin.ext (by rw [Fin.val_ofNat,Nat.mod_eq_of_lt j.isLt]))]
  · intro k hk ne
    apply ite_eq_right
    intro he
    have v := congrArg Fin.val he
    rw [Fin.val_ofNat,Nat.mod_eq_of_lt (mem_range.mp hk)] at v
    exact ne v.symm
  · exact fun h => (h (mem_range.mpr j.isLt)).elim

theorem of_add (p : ℕ) [NeZero p] (k n : ℕ) :
    Fin.ofNat p (k+n)=Fin.ofNat p k + Fin.ofNat p n :=
  Nat.cast_add (R:=Fin p) k n

variable (h : p≠q) (odd : Odd q)
include h odd

theorem telescope (j : Fin p) :
    (∑ k ∈ range q, if j=Fin.ofNat p k then w q k else 0) =
      primitive p q j.val - primitive p q (j-Fin.ofNat p q).val := by
  let g (k : ℕ) := if j=Fin.ofNat p k then primitive p q k else 0
  have a (k : ℕ) (hk : k∈range q) :
      g k-g (k+p) = if j=Fin.ofNat p k then w q k else 0 := by
    have z : Fin.ofNat p p = 0 := Fin.ext (by rw [Fin.val_ofNat,Nat.mod_self,Fin.val_zero])
    rw [show g (k+p) = if j=Fin.ofNat p k then primitive p q (k+p) else 0 by
      simp only [g,of_add,z,add_zero]]
    unfold g
    split_ifs <;> simp [difference h odd,Nat.mod_eq_of_lt (mem_range.mp hk)]
  have b (k : ℕ) : g (k+q) = if j-Fin.ofNat p q=Fin.ofNat p k then primitive p q k else 0 := by
    unfold g
    simp only [of_add,periodic,sub_eq_iff_eq_add]
  rw [←sum_congr rfl a,exchange,sum_sub_distrib]
  simp only [b]
  exact congrArg₂ (·-·) (bucket j (primitive p q)) (bucket _ (primitive p q))

theorem difference (j : Fin p) :
    (q:ℤ)*(primitive p q j.val-primitive p q (j-Fin.ofNat p q).val) =
    folded q j - (if j=0 then 1 else 0) + (if j=Fin.ofNat p q then 1 else 0) := by
  rw [←telescope h odd,folded,sum_range_succ,odd.neg_one_pow,Nat.choose_self,Nat.cast_one,
    mul_one,mul_sum]
  have eq (k : ℕ) (hk : k∈range q) :
      (if j=Fin.ofNat p k then (-1:ℤ)^k*q.choose k else 0) =
      (q:ℤ)*(if j=Fin.ofNat p k then w q k else 0) +
        (if k=0 then (if j=0 then 1 else 0) else 0) := by
    by_cases z : k=0
    · simp [z,start]
    rw [ite_eq_right z,add_zero,mul_ite_zero,scaled (Nat.pos_of_ne_zero z) (mem_range.mp hk)]
  rw [sum_congr rfl eq,sum_add_distrib,sum_ite_eq' _ (0:ℕ),ite_eq_left (mem_range.mpr hq.out.pos)]
  split_ifs <;> ring

#print axioms telescope
#print axioms difference

end
end Proofs.Beal.VariableOrbitUniversalFold
