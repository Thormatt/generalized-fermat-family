module

public import Proofs.Beal.VariableOrbitRoomRealGap
public import Proofs.Beal.VariableOrbitBTIndex
import Mathlib.Tactic

/-! # One power restriction forces every small real defect to vanish -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomPowerGap
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitBernoulliFinite (row)
open VariableOrbitUniversalAlgebra (P)
open VariableOrbitRankArithmetic (Preliminary)
open VariableOrbitRoomRealDefect (score)
open scoped Classical

def good (k p q : ℕ) : Prop := ((p-1)/2).Coprime (q^k.factorial-1)

def pool (k L X : ℕ) := (VariableOrbitBTIndex.pool L X).filter fun z => good k z.1 z.2

variable {p q k L X : ℕ} [Fact p.Prime] [hq : Fact q.Prime]
    (a : Preliminary p q) (h : good k p q)

include a h

theorem avoid (j : ℕ) (lo : 1≤j) (hi : j≤k) :
    Nat.Coprime (orderOf (q:ZMod p)) (q^j-1) := by
  have e : (p-1)/2 = orderOf (q:ZMod p) := by have := a.size; omega
  rw [← e]
  exact Nat.Coprime.of_dvd_right ((Nat.pow_sub_one_dvd_pow_sub_one_iff
    hq.out.one_lt).mpr (Nat.dvd_factorial lo hi)) h

theorem large (bad : ¬row p q (q-1) ∣ P p q) : k < score p q :=
  VariableOrbitRoomRealGap.large a (avoid a h) bad

theorem recover (low : score p q ≤ k) : row p q (q-1) ∣ P p q :=
  VariableOrbitRoomRealGap.recover a (avoid a h) low

omit a h in
theorem mem {p q : ℕ} (hx : (p,q) ∈ pool k L X) :
    (p,q) ∈ VariableOrbitBTIndex.pool L X ∧ good k p q :=
  Finset.mem_filter.mp hx

#print axioms avoid
#print axioms large
#print axioms recover
#print axioms mem

end
end Proofs.Beal.VariableOrbitRoomPowerGap
