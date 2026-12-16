module

public import Proofs.Beal.VariableOrbitUniversalAlgebra
public import Proofs.Beal.VariableOrbitGeneralIntervals
import Mathlib.Tactic

/-! # Parity of the universal mixed projections -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitGeneralParity
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset MonoidAlgebra
open VariableOrbitProgressionConvolution (z coeff_pack)
open VariableOrbitUniversalCut (label prime_ne)
open VariableOrbitUniversalAlgebra (B)
open VariableOrbitGeneralIntervals (index bound)
open VariableOrbitProgressionSum (opposite)
variable {p q t : ℕ} [hq : Fact q.Prime] [hp : Fact p.Prime] (ne : p≠q)
local notation "U" => (ZMod p)ˣ
local notation "V" => (ZMod q)ˣ
local notation "F" => ZMod q
include ne

theorem complement (i : U) : index q (-i)+index q i=q-1 := by
  let _ : NeZero (i:ZMod p) := ⟨i.ne_zero⟩
  have eq : label p q ((-i:U):ZMod p).val = -1-label p q (i:ZMod p).val := by
    rw [label,label,Units.val_neg,ZMod.val_neg_of_ne_zero _,Nat.cast_sub (i:ZMod p).val_lt.le,
      mul_sub,neg_mul _ (p:F),inv_mul_cancel₀ (prime_ne ne)]
  have neg : (-1:F).val = q-1 := by rw [ZMod.val_neg_of_ne_zero _,ZMod.val_one]
  have h : (label p q (i:ZMod p).val).val ≤ (-1:F).val := by
    rw [neg]
    exact Nat.le_pred_of_lt (ZMod.val_lt _)
  rw [index,index,eq,ZMod.val_sub h,Nat.sub_add_cancel h,neg]

theorem z_B (odd : Odd q)
    (lo : 1<t) (hi : t<q-1) (ev : Even t) : z p q*B p q t= -B p q t := by
  let e := q-1-t
  have pos : 0 < e := by unfold e;omega
  have lt : e < q-1 := by unfold e;omega
  have even : Even e := by
    obtain ⟨k,hk⟩ := odd
    obtain ⟨u,hu⟩ := ev
    exact ⟨k-u,by unfold e;omega⟩
  apply MonoidAlgebra.ext
  ext i
  rw [z,coeff_single_mul_apply,inv_neg,inv_one,neg_one_mul,B,coeff_neg,
    Finsupp.neg_apply,coeff_pack,coeff_pack,one_mul,eq_neg_iff_add_eq_zero,←mul_add]
  change _ * (VariableOrbitUniversalRows.partialSum q e (index q (-i)) +
    VariableOrbitUniversalRows.partialSum q e (index q i)) = 0
  rw [VariableOrbitUniversalRows.partialSum,VariableOrbitUniversalRows.partialSum,
    ←opposite (bound _) even,
    ←VariableOrbitProgressionSum.one (bound _) e,←sum_add_distrib]
  suffices k : ∀ b : V,
      (if ((-b:V):F).val ≤ index q (-i) then (b:F)^e else 0) +
      (if (b:F).val ≤ index q i then (b:F)^e else 0) = (b:F)^e by
    rw [sum_congr rfl (fun b _ => k b),FiniteField.sum_pow_units,ZMod.card,
      ite_eq_right (Nat.not_dvd_of_pos_of_lt pos lt),mul_zero]
  intro b
  let _ : NeZero (b:F) := ⟨b.ne_zero⟩
  have c := complement ne i
  have y := (b:F).val_lt
  rw [Units.val_neg,ZMod.val_neg_of_ne_zero _]
  split_ifs <;> first | omega | simp

#print axioms complement
#print axioms z_B

end
end Proofs.Beal.VariableOrbitGeneralParity
