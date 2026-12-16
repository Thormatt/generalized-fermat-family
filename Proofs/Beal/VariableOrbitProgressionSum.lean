module

public import Proofs.Beal.VariableOrbitCompositeNatural
import Mathlib.Tactic

/-! # Evaluate the two interval contributions and the constant in a mixed row -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProgressionSum
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitCompositeProjection (pair crt row)
open VariableOrbitCompositeMixed (lower mem)
variable {p q t : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "U" => (ZMod p)ˣ
local notation "V" => (ZMod q)ˣ

variable {e a : ℕ}

theorem one (size : a<q) (e : ℕ) :
    (∑ b : V, if (b:Q).val ≤ a then (b:Q)^e else 0) =
      ∑ k ∈ Ico 1 (a+1), (k:Q)^e := by
  rw [←sum_filter]
  apply sum_bij (fun (i : V) _ => (i:Q).val)
  · intro i hi
    exact mem_Ico.mpr ⟨ZMod.val_pos.mpr i.ne_zero,Nat.lt_succ_of_le (mem_filter.mp hi).2⟩
  · intro i _ j _ eq
    exact Units.ext (ZMod.val_injective q eq)
  · intro k hk
    obtain ⟨pos,le⟩ := mem_Ico.mp hk
    have lt : k<q := by omega
    have nz : (k:Q)≠0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt pos lt
    refine ⟨Units.mk0 (k:Q) nz,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩ <;>
      rw [show ((Units.mk0 (k:Q) nz:V):Q)=(k:Q) from rfl,ZMod.val_natCast_of_lt lt]
    omega
  intro b _
  rw [ZMod.natCast_zmod_val]

theorem opposite (size : a<q) (even : Even e) :
    (∑ b : V, if ((-b:V):Q).val ≤ a then (b:Q)^e else 0) =
      ∑ k ∈ Ico 1 (a+1), (k:Q)^e := by
  rw [←one size e,←Equiv.sum_comp (Equiv.neg V)
    (fun b : V => if (b:Q).val ≤ a then (b:Q)^e else 0)]
  simp only [Equiv.neg_apply,Units.val_neg,even.neg_pow]

theorem constant (c : Prop) [Decidable c] (pos : 0 < e) (lt : e < q-1) :
    (∑ b : V, if c then (b:Q)^e else 0) = 0 := by
  by_cases yes : c
  · simp only [yes,ite_true]
    rw [FiniteField.sum_pow_units,ZMod.card,ite_eq_right (Nat.not_dvd_of_pos_of_lt pos lt)]
  simp [yes]

#print axioms one
#print axioms opposite
#print axioms constant

end
end Proofs.Beal.VariableOrbitProgressionSum
