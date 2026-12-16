module

public import Proofs.Beal.VariableOrbitRoomRealOrder
import Mathlib.Tactic

/-! # Forbidden multiplicative orders give a gap in the real defect -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomRealGap
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open VariableOrbitBernoulliFinite (row)
open VariableOrbitUniversalAlgebra (P)
open VariableOrbitRankArithmetic (Preliminary)
open VariableOrbitRoomRealDefect (score)
open VariableOrbitRoomRealOrder (witness)

variable {p q : ℕ} [Fact p.Prime] [hq : Fact q.Prime] (a : Preliminary p q)
include a

theorem order (bad : ¬row p q (q-1) ∣ P p q) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∣ orderOf (q:ZMod p) ∧ ℓ ≠ q ∧
      0 < orderOf (q:ZMod ℓ) ∧ orderOf (q:ZMod ℓ) ≤ score p q := by
  obtain ⟨ℓ,pr,dv,ne,j,pos,bound,hit⟩ := witness a bad
  have pow : (q:ZMod ℓ)^j = 1 := by
    have z := (ZMod.natCast_eq_zero_iff (q^j-1) ℓ).mpr hit
    rw [Nat.cast_sub (show 1 ≤ q^j from Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hq.out.ne_zero)),Nat.cast_one,Nat.cast_pow,sub_eq_zero] at z
    exact z
  have d := orderOf_dvd_of_pow_eq_one pow
  exact ⟨ℓ,pr,dv,ne,Nat.pos_of_dvd_of_pos d pos,(Nat.le_of_dvd pos d).trans bound⟩

theorem large {k : ℕ}
    (avoid : ∀ j : ℕ, 1 ≤ j → j ≤ k → Nat.Coprime (orderOf (q:ZMod p)) (q^j-1))
    (bad : ¬row p q (q-1) ∣ P p q) : k < score p q := by
  obtain ⟨ℓ,pr,dv,_,j,pos,bound,hit⟩ := witness a bad
  exact lt_of_not_ge fun small =>
    pr.ne_one (Nat.eq_one_of_dvd_coprimes (avoid j pos (bound.trans small)) dv hit)

theorem recover {k : ℕ}
    (avoid : ∀ j : ℕ, 1 ≤ j → j ≤ k → Nat.Coprime (orderOf (q:ZMod p)) (q^j-1))
    (small : score p q ≤ k) : row p q (q-1) ∣ P p q := by
  by_contra bad
  exact (large a avoid bad).not_ge small

#print axioms order
#print axioms large
#print axioms recover

end
end Proofs.Beal.VariableOrbitRoomRealGap
