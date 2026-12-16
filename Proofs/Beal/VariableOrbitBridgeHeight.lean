module

public import Proofs.Beal.VariableOrbitBridgeFactorial
public import Proofs.Beal.VariableOrbitBridgeEntry
import Mathlib.Tactic

/-! # Explicit height bound for integral divided Bernoulli entries -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBridgeHeight
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitBernoulliRational (entry)
open VariableOrbitBridgeFactorial (integral)
variable {p n L a : ℕ}

def scale (p n : ℕ) := n.factorial * n * p

theorem size (hp : 0 < p) (hn : 0 < n) (pp : p ≤ L) (nn : n ≤ L) :
    0 < scale p n ∧ scale p n ≤ L^(4*n) := by
  refine ⟨Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) hn) hp,?_⟩
  have e := Nat.mul_le_mul (Nat.mul_le_mul
    (n.factorial_le_pow.trans (Nat.pow_le_pow_left nn _)) nn) pp
  rw [←pow_succ,←pow_succ] at e
  exact e.trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem move (hp : 0 < p) (a : ℕ) {k : ℕ} (le : k ≤ n) :
    (p:ℚ)^n * ((a:ℚ)/p)^(n-k) = (p:ℚ)^k * (a:ℚ)^(n-k) := by
  have s := (pow_add (p:ℚ) k (n-k)).symm
  rw [Nat.add_sub_of_le le] at s
  rw [←s,div_pow]
  field_simp

private theorem expand (hp : 0 < p) (hn : 0 < n) (a : ℕ) :
    (scale p n:ℚ) * entry p n a =
      ∑ k ∈ range n, ((n.factorial:ℚ)*bernoulli k) * (n.choose k:ℚ) * p^k * a^(n-k) := by
  have pp : (p:ℚ)*(p:ℚ)^(n-1) = (p:ℚ)^n := by
    rw [←pow_succ', Nat.sub_add_cancel hn]
  change (scale p n:ℚ) * ((p:ℚ)^(n-1) *
    VariableOrbitBernoulliDifference.divided n ((a:ℚ)/p)) = _
  rw [VariableOrbitBernoulliDifference.formula,scale]
  push_cast
  calc
    _ = ((n.factorial:ℚ)*(p:ℚ)^n) *
        ∑ k ∈ range n, bernoulli k * (n.choose k:ℚ) * ((a:ℚ)/p)^(n-k) := by
        rw [←pp]
        field_simp
    _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k hk
        rw [mul_assoc _ ((p:ℚ)^k) _,←move hp a (mem_range.mp hk).le]
        ring

theorem height (hp : 0 < p) (hn : 0 < n) (pp : p ≤ L) (nn : n ≤ L)
    (ha : a ≤ p) : VariableOrbitBridgeEntry.Small L (4*n) (scale p n) (entry p n a) := by
  have prev (k : ℕ) (hk : k ∈ range n) := integral nn (mem_range.mp hk)
  choose! b hb bound using prev
  refine ⟨∑ k ∈ range n, b k * (n.choose k:ℤ) * p^k * a^(n-k),?_,?_⟩
  · rw [expand hp hn]
    push_cast
    exact sum_congr rfl fun k hk => by rw [hb k hk]
  apply (Int.natAbs_sum_le _ _).trans
  calc
    _ ≤ ∑ _k ∈ range n, L^(4*n-1) := by
      refine sum_le_sum fun k hk => ?_
      have lt := mem_range.mp hk
      simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
      refine (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (bound k hk) (VariableOrbitBridgeFactorial.choose nn lt.le))
          (Nat.pow_le_pow_left pp _)) (Nat.pow_le_pow_left (ha.trans pp) _)).trans ?_
      rw [←pow_add,←pow_add,←pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul,card_range]
      exact (Nat.mul_le_mul_right _ nn).trans
        (by rw [←pow_succ', show 4*n-1+1=4*n by omega])

#print axioms size
#print axioms height

end
end Proofs.Beal.VariableOrbitBridgeHeight
