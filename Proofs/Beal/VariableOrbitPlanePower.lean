module

public import Proofs.Beal.VariableOrbitNearReal
public import Proofs.Beal.VariableOrbitPlaneCut
import Mathlib.Tactic

/-! # The common square cutoff reaches every fixed exponent below one half -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPlanePower
noncomputable section

open Filter
open VariableOrbitPlaneCut (k)
open VariableOrbitNearRoot (u)

theorem power {J X v N q : ℕ} (pos : 0<J) (large : 2≤v)
    (lv : v^(32*J) ≤ X) (le : q≤X) (hq : 0<q) (lo : X ≤ (2*N*v^7)^2) :
    q^J ≤ N^(2*J)*q := by
  have cost : (4*v^14)^J ≤ X := by
    rw [pow_mul] at lv
    apply le_trans _ lv
    apply Nat.pow_le_pow_left
    calc
      _ ≤ v^2 * v^14 := Nat.mul_le_mul_right _ (by nlinarith)
      _ ≤ v^32 := by rw [←pow_add]; exact Nat.pow_le_pow_right (by omega) (by decide)
  have step : X^J ≤ N^(2*J)*X := calc
    _ ≤ ((2*N*v^7)^2)^J := Nat.pow_le_pow_left lo _
    _ = (N^2 * (4*v^14))^J := by rw [show (2*N*v^7)^2 = N^2 * (4*v^14) by ring]
    _ = N^(2*J)*(4*v^14)^J := by rw [mul_pow,←pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ cost
  have high : X^(J-1) ≤ N^(2*J) := by
    apply le_of_mul_le_mul_right _ (hq.trans_le le)
    rw [←pow_succ,Nat.sub_add_cancel pos]
    exact step
  have red := (Nat.pow_le_pow_left le (J-1)).trans high
  simpa only [← pow_succ,Nat.sub_add_cancel pos] using Nat.mul_le_mul_right q red

theorem threshold {ε : ℝ} (ep : 0<ε) :
    ∃ K : ℕ, 32≤K ∧ ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, q≤X → 0<q →
      (q:ℝ)^(1/2-ε) ≤ ((2*k X (u K X)+1:ℕ):ℝ) := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (1/(2*ε))
  have pos : 0<J := by exact_mod_cast (show (0:ℝ)<J by exact lt_trans (by positivity) hJ)
  have enough : 1 ≤ 2*ε*J := by
    rw [mul_comm]
    exact ((div_lt_iff₀ (by positivity)).mp hJ).le
  have kp : 0<32*J := by omega
  refine ⟨32*J,by omega,?_⟩
  filter_upwards [(VariableOrbitNearRoot.large (32*J) kp).eventually (eventually_ge_atTop 2)]
    with X large
  intro q le hq
  have lv := VariableOrbitNearRoot.lower (32*J) kp X
  have small : u (32*J) X ^ 32 ≤ X :=
    (Nat.pow_le_pow_right (by omega : 0 < u (32*J) X) (by omega : 32 ≤ 32*J)).trans lv
  exact VariableOrbitNearReal.compare pos enough hq
    (power pos large lv le hq (VariableOrbitPlaneCut.lower large small))

#print axioms power
#print axioms threshold

end
end Proofs.Beal.VariableOrbitPlanePower
