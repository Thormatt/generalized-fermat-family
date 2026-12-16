module

public import Proofs.Beal.VariableOrbitNearInitial
public import Proofs.Beal.VariableOrbitNearRoot
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Every fixed power below the square root of the right prime -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitNearReal
noncomputable section

open Filter
open VariableOrbitNearInitial (k)
open VariableOrbitNearRoot (u)
variable {K q t v : ℕ}

theorem power (pos : 0<K) (large : 2≤v) (le : v^K ≤ t)
    (gt : t^104 < q) (hi : q ≤ 2*t^104) :
    q^K ≤ (2*k t v+1)^(2*K)*q := by
  have vt := (Nat.le_self_pow pos.ne' v).trans le
  have lower : t^52 ≤ (2*k t v+1)*v^7 :=
    (VariableOrbitNearInitial.lower (by omega) vt).trans (Nat.mul_le_mul_right _ (by omega))
  have cost : 2^K*(v^K)^14 ≤ q := calc
    _ ≤ t*t^14 := Nat.mul_le_mul ((Nat.pow_le_pow_left large _).trans le)
      (Nat.pow_le_pow_left le _)
    _ = t^15 := (pow_succ' t 14).symm
    _ ≤ t^104 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ q := gt.le
  calc
    _ ≤ (2*t^104)^K := Nat.pow_le_pow_left hi _
    _ = 2^K*(t^52)^(2*K) := by rw [mul_pow,←pow_mul,←pow_mul,show 104*K = 52*(2*K) by ring]
    _ ≤ 2^K*((2*k t v+1)*v^7)^(2*K) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lower _)
    _ = (2*k t v+1)^(2*K)*(2^K*(v^K)^14) := by
      rw [mul_pow,←pow_mul v,←pow_mul v,show 7*(2*K) = K*14 by ring,mul_left_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ cost

theorem compare {ε : ℝ} {N : ℕ} (pos : 0<K) (enough : 1 ≤ 2*ε*K)
    (hq : 0<q) (bound : q^K ≤ N^(2*K)*q) :
    (q:ℝ)^(1/2-ε) ≤ (N:ℝ) := by
  have qp : (0:ℝ) < q := by positivity
  have exp : (1/2-ε)*((2*K:ℕ):ℝ)+1 ≤ K := by push_cast; linarith
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 2*K ≠ 0 by omega)).mp
  apply le_of_mul_le_mul_right _ qp
  rw [← Real.rpow_mul_natCast qp.le,← Real.rpow_add_one qp.ne']
  calc
    _ ≤ (q:ℝ)^(K:ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) exp
    _ = (q:ℝ)^K := Real.rpow_natCast _ _
    _ ≤ _ := by exact_mod_cast bound

theorem threshold {ε : ℝ} (ep : 0<ε) :
    ∃ K : ℕ, 0<K ∧ ∀ᶠ t : ℕ in atTop, ∀ q : ℕ, t^104<q → q≤2*t^104 →
      (q:ℝ)^(1/2-ε) ≤ ((2*k t (u K t)+1:ℕ):ℝ) := by
  obtain ⟨K,hK⟩ := exists_nat_gt (1/(2*ε))
  have kp : 0<K := by exact_mod_cast (show (0:ℝ)<K by exact lt_trans (by positivity) hK)
  have enough : 1 ≤ 2*ε*K := by
    rw [mul_comm]
    exact ((div_lt_iff₀ (by positivity)).mp hK).le
  refine ⟨K,kp,?_⟩
  filter_upwards [(VariableOrbitNearRoot.large K kp).eventually (eventually_ge_atTop 2)]
    with t hv
  intro q lo hi
  exact compare kp enough (by omega) (power kp hv (VariableOrbitNearRoot.lower K kp t) lo hi)

#print axioms power
#print axioms compare
#print axioms threshold

end
end Proofs.Beal.VariableOrbitNearReal
