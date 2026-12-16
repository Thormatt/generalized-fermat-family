module

public import Proofs.Beal.VariableOrbitOddDeepParity
import Mathlib.Tactic

/-! # Exchanging the coordinates forces the correlation to vanish -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepSwap
open Finset
noncomputable section
set_option maxHeartbeats 1000000

variable {q : ℕ} [hq : Fact q.Prime]
local notation "F" => ZMod q
open VariableOrbitOddDeepParity VariableOrbitOddDeepTransform
theorem exchange (l : F) {t : F} (ht : t≠0) :
    t * psi l l t⁻¹ = psi l l t := by
  unfold psi
  rw [←Equiv.sum_comp (Equiv.mulLeft₀ t ht)
    (fun x : F => W l x * l^(x*t⁻¹).val),mul_sum]
  apply sum_congr rfl
  intro x _
  simp only [Equiv.mulLeft₀_apply,W,mul_inv,mul_comm t x,mul_inv_cancel_right₀ ht]
  linear_combination l^x.val * l^(x*t).val * x⁻¹ * mul_inv_cancel₀ ht

theorem two (hl : 3<q) : (2:F)≠0 := by
  have nz : (↑(2:ℕ) : F)≠0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  simpa using nz

theorem vanish (hl : 3<q) {l b : F} (ne : l≠1) (nm : l≠ -1)
    (eq : ∀ t : F, (∑ x : F, W l x * Z l (x*t)) = t*b) (t : F) :
    psi l l t = 0 := by
  have z := weight hl ne nm eq
  by_cases ht : t=0
  · simpa [psi,ht] using z
  have flip (x : F) (hx : x≠0) : psi l l x + psi l l (-x) = 0 := by
    rw [identity hl ne eq hx,z,mul_zero]
  have e := exchange l (neg_ne_zero.mpr ht)
  rw [inv_neg,neg_mul] at e
  apply (mul_eq_zero.mp _).resolve_left (two hl)
  linear_combination flip t ht + t * flip t⁻¹ (inv_ne_zero ht) - exchange l ht + e

#print axioms exchange
#print axioms vanish

end
end Proofs.Beal.VariableOrbitOddDeepSwap
