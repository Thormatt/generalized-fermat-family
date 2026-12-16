module

public import Proofs.Beal.VariableOrbitReverseResultant
public import Proofs.Beal.VariableOrbitBernoulliNumerator
import Mathlib.Tactic

/-! # Uniform stability of any finite range of odd moments at every sufficiently large prime -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitReverseRange
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitReverseResultant (factor nonzero reduce)
open VariableOrbitBernoulliNumerator (primitive)
open VariableOrbitBernoulliFinite (row)
open VariableOrbitProgressionConvolution (M)
variable {p q k : ℕ} [Fact p.Prime]

def limit (p k : ℕ) [Fact p.Prime] : ℕ :=
  p+k+∑ n ∈ range (k+1), (factor (primitive p).choose n).num.natAbs

def Initial (p q k : ℕ) [Fact p.Prime] [Fact q.Prime] : Prop :=
  ∀ n : ℕ, n≤k → Odd n → row p q n ∣ M p q

theorem size (p k : ℕ) [Fact p.Prime] : p+k≤limit p k := Nat.le_add_right _ _

theorem individual (large : 2<p) (lt : limit p k < q)
    {n : ℕ} (lo : n≤k) (odd : Odd n) :
    ¬(q:ℤ) ∣ (factor (primitive p).choose n).num := by
  let g := (primitive p).choose
  have gen : orderOf g=p-1 := (primitive p).choose_spec
  have pos := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr (nonzero large gen odd))
  have le : (factor g n).num.natAbs ≤ limit p k := by
    refine le_trans ?_ (Nat.le_add_left _ (p+k))
    exact single_le_sum (f:=fun i => (factor g i).num.natAbs) (fun i _ => Nat.zero_le _)
      (mem_range.mpr (by omega : n<k+1))
  rw [Int.natCast_dvd]
  exact Nat.not_dvd_of_pos_of_lt pos (le.trans_lt lt)

theorem initial [hq : Fact q.Prime] (large : 2<p) (lt : limit p k < q) : Initial p q k := by
  have cap := (size p k).trans_lt lt
  have odd := hq.out.odd_of_ne_two (by omega)
  intro n lo o
  rw [VariableOrbitBernoulliOdd.criterion large odd (primitive p).choose_spec,isCoprime_comm]
  exact (reduce large (by omega : p≠q) o (by omega : n<q)).mp (individual large lt lo o)

#print axioms individual
#print axioms initial

end
end Proofs.Beal.VariableOrbitReverseRange
