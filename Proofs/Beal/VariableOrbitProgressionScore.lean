module

public import Proofs.Beal.VariableOrbitProgressionProjection
public import Proofs.Beal.VariableOrbitRayFourier
import Mathlib.Tactic

/-! # One exceptional quadratic sign forces the axis score -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProgressionScore
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitJacobiAxisFold (score mark)
variable {p q d : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "P" => ZMod p
local notation "Q" => ZMod q

open VariableOrbitProgressionProjection (sign signs project)

theorem squares (large : 5≤q) : ∑ i ∈ range q, (i:Q)^2=0 := by
  rw [←VariableOrbitRayFourier.to_range (p:=q) (fun n => (n:Q)^2)]
  simp only [ZMod.natCast_zmod_val]
  exact FiniteField.sum_pow_lt_card_sub_one Q 2 (by rw [ZMod.card]; omega)

theorem visible {ℓ : ℕ} (large : 5≤q) (mod : p%4=3) (odd : Odd d)
    (pos : 0<ℓ) (lt : ℓ<q)
    (values : ∀ i : ℕ, 0 < i → i < q → legendreSym p i=if i=ℓ then -1 else 1) :
    ∃ y : P, score q d y≠0 := by
  by_contra! empty
  have zero := project empty (sign q)
  have term (i : ℕ) (hi : i ∈ range q) :
      (i:Q)^2 * (sign q ((-(i:P))^d) - sign q ((i:P)^d)) =
        -2*(i:Q)^2 + (if i=ℓ then 4*(ℓ:Q)^2 else 0) := by
    rw [signs mod odd]
    by_cases z : i=0
    · subst i
      simp [pos.ne]
    rw [values i (Nat.pos_of_ne_zero z) (mem_range.mp hi)]
    split
    · subst i
      push_cast
      ring
    push_cast
    ring
  rw [sum_congr rfl term,sum_add_distrib,←mul_sum,squares large,mul_zero,zero_add,
    sum_ite_eq' _ _ _,ite_eq_left (mem_range.mpr lt)] at zero
  have n : (4:Q)≠0 := by
    rw [←Nat.cast_ofNat,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) large
  have nl : (ℓ:Q)≠0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt pos lt)
  exact mul_ne_zero n (pow_ne_zero _ nl) zero

#print axioms squares
#print axioms visible

end
end Proofs.Beal.VariableOrbitProgressionScore
