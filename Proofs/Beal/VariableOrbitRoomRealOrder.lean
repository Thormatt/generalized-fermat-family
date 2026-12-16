module

public import Proofs.Beal.VariableOrbitRoomRealAction
public import Proofs.Beal.VariableOrbitRoomRealGroup
import Mathlib.Tactic

/-! # A real defect forces a small order modulo a prime divisor of the half order -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomRealOrder
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open VariableOrbitBernoulliFinite (row)
open VariableOrbitUniversalAlgebra (P)
open VariableOrbitRankArithmetic (Preliminary)
open VariableOrbitRoomRealDefect (score)
set_option synthInstance.maxHeartbeats 200000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "F" => ZMod q

omit hp in
theorem factor {ℓ n : ℕ} (prime : ℓ.Prime) (ne : ℓ ≠ q)
    (dv : ℓ ∣ ∏ i : Fin n, (q^n - q^i.val)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ ℓ ∣ q^j - 1 := by
  obtain ⟨i,_,hi⟩ := (prime.prime.dvd_finsetProd_iff _).mp dv
  have eq : q^n - q^i.val = q^i.val * (q^(n-i.val) - 1) := by
    rw [Nat.mul_sub,← pow_add,Nat.add_sub_of_le i.isLt.le,mul_one]
  rw [eq] at hi
  have nq : ¬ ℓ ∣ q := prime.coprime_iff_not_dvd.mp ((Nat.coprime_primes prime hq.out).mpr ne)
  refine ⟨n-i.val,Nat.sub_pos_of_lt i.isLt,Nat.sub_le _ _,?_⟩
  exact (prime.dvd_mul.mp hi).resolve_left (fun h => nq (prime.dvd_of_dvd_pow h))

theorem witness (a : Preliminary p q) (bad : ¬row p q (q-1) ∣ P p q) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∣ orderOf (q:ZMod p) ∧ ℓ ≠ q ∧
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ score p q ∧ ℓ ∣ q^j - 1 := by
  let _ := VariableOrbitRoomRealDefect.finite p q
  have pos : 0 < orderOf (q:ZMod p) := by have := a.size; have := a.big; omega
  obtain ⟨f,per,ne⟩ := VariableOrbitRoomRealAction.action a bad
  obtain ⟨ℓ,hℓ,dv,order⟩ := VariableOrbitRoomRealGroup.prime pos per ne
  have diff : ℓ ≠ q := by
    intro e
    have qd : q ∣ orderOf (q:ZMod p) := e ▸ dv
    have qp : q ∣ p-1 := qd.trans (a.size ▸ dvd_mul_left _ 2)
    have zero := (ZMod.natCast_eq_zero_iff (p-1) q).mpr qp
    rw [Nat.cast_sub hp.out.one_le,Nat.cast_one,sub_eq_zero] at zero
    exact a.cop zero
  exact ⟨ℓ,hℓ,dv,diff,factor hℓ diff order⟩

#print axioms factor
#print axioms witness

end
end Proofs.Beal.VariableOrbitRoomRealOrder
