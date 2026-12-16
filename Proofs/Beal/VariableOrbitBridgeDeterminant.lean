module

public import Proofs.Beal.VariableOrbitBridgePolynomial
public import Proofs.Beal.VariableOrbitReverseResultant
import Mathlib.Tactic

/-! # Linear in the conductor height exponent for an odd resultant -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBridgeDeterminant
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitBridgePolynomial (degree matrix)
open VariableOrbitBernoulliRows (form oddPart)
open VariableOrbitReverseResultant (factor)
variable {p c d D : ℕ}

private theorem integral (M : Matrix (Fin d) (Fin d) ℤ)
    (small : ∀ i j, (M i j).natAbs ≤ p^c) :
    M.det.natAbs ≤ d.factorial * (p^c)^d := by
  rw [Matrix.det_apply']
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin d), (p^c)^d := by
      refine sum_le_sum fun σ _ => ?_
      rw [Int.natAbs_mul, Int.cast_id, Int.units_natAbs, one_mul, Int.natAbs_prod]
      exact (Finset.prod_le_prod (fun i _ => small (σ i) i)).trans (by simp)
    _ = _ := by simp [Fintype.card_perm]

private theorem factorial (hp : 2 ≤ p) (hd : d ≤ 2*p) :
    d.factorial * (p^c)^d ≤ p^(((2+c)*2)*p) := by
  have cap : d ≤ p^2 := hd.trans (by rw [sq]; exact Nat.mul_le_mul_right _ hp)
  calc
    _ ≤ (p^2)^d * (p^c)^d :=
      Nat.mul_le_mul_right _ (d.factorial_le_pow.trans (Nat.pow_le_pow_left cap _))
    _ = p^((2+c)*d) := by rw [←mul_pow,←pow_add,←pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hd)

theorem scaled (M : Matrix (Fin d) (Fin d) ℚ)
    (hp : 2 ≤ p) (hd : d ≤ 2*p) (pos : 0 < D)
    (small : ∀ i j, VariableOrbitBridgeEntry.Small p c D (M i j)) :
    M.det.num.natAbs ≤ p^(((2+c)*2)*p) := by
  unfold VariableOrbitBridgeEntry.Small at small
  choose f scale le using small
  let A : Matrix (Fin d) (Fin d) ℤ := Matrix.of f
  have cap : A.det.natAbs ≤ p^(((2+c)*2)*p) :=
    (integral A le).trans (factorial hp hd)
  have eq : A.map (fun x => (x:ℚ)) = (D:ℚ) • M := by
    ext i j
    exact scale i j
  have det : (A.det:ℚ) = (D:ℚ)^d * M.det := by
    rw [Int.cast_det,eq,Matrix.det_smul,Fintype.card_fin]
  have nz : (D:ℚ)^d ≠ 0 := by positivity
  by_cases zero : A.det = 0
  · rw [zero,Int.cast_zero] at det
    rw [(mul_eq_zero.mp det.symm).resolve_left nz]
    simp
  apply le_trans _ cap
  apply Int.natAbs_le_of_dvd_ne_zero _ zero
  have div := Rat.num_dvd A.det (show (D:ℤ)^d ≠ 0 by positivity)
  rwa [Rat.divInt_eq_div,Int.cast_pow,Int.cast_natCast,det,mul_div_cancel_left₀ _ nz] at div

theorem height (n : ℕ) : ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime], 2 < p →
    ∀ g : (ZMod p)ˣ, (factor g n).num.natAbs ≤ p^(C*p) := by
  obtain ⟨c,h⟩ := matrix n
  refine ⟨(2+c)*2,fun p _ large g => ?_⟩
  obtain ⟨D,pos,col⟩ := h p large
  exact scaled _ (by omega) (degree g n) pos (col g _ _)

#print axioms scaled
#print axioms height

end
end Proofs.Beal.VariableOrbitBridgeDeterminant
