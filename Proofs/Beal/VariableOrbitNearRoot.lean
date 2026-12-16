module

public import Proofs.Beal.VariableOrbitMassDivisors
import Mathlib.Tactic

/-! # An integral parameter for uniform near-square-root estimates -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitNearRoot
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Filter

def u (K t : ℕ) : ℕ := Nat.findGreatest (fun i => i^K ≤ t) t

theorem large (K : ℕ) (pos : 0<K) : Tendsto (u K) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop (n^K)] with t h
  exact Nat.le_findGreatest (P:=fun i => i^K ≤ t)
    ((Nat.le_self_pow pos.ne' n).trans h) h

theorem lower (K : ℕ) (pos : 0<K) (t : ℕ) : (u K t)^K ≤ t :=
  Nat.findGreatest_spec (P:=fun i => i^K ≤ t) (Nat.zero_le t)
    (by rw [zero_pow pos.ne']; exact Nat.zero_le _)

theorem scale (K : ℕ) (pos : 0<K) :
    ∀ᶠ t : ℕ in atTop, (u K t)^K ≤ t ∧ t ≤ (u K t)^(2*K) := by
  filter_upwards [(large K pos).eventually (eventually_ge_atTop 2)] with t h
  refine ⟨lower K pos t,?_⟩
  have lt : t < (u K t+1)^K := by
    by_contra! small
    have yes : u K t+1 ≤ u K t := Nat.le_findGreatest (P:=fun i => i^K ≤ t)
      ((Nat.le_self_pow pos.ne' _).trans small) small
    omega
  apply lt.le.trans
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by nlinarith) K

#print axioms large
#print axioms scale

end
end Proofs.Beal.VariableOrbitNearRoot
