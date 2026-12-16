module

public import Proofs.Beal.VariableOrbitPairUnique
public import Proofs.Beal.VariableOrbitPairResidue
public import Proofs.Beal.VariableOrbitBridgeVariance
import Mathlib.Tactic

/-! # Diagonal correction for ordered prime products -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairDiagonal
noncomputable section

open Finset
open VariableOrbitPairUnique (products squares multiplicity)
open VariableOrbitBridgeVariance (hits)
set_option maxHeartbeats 1200000

variable (Q : Finset ℕ) (pr : ∀ n ∈ Q, n.Prime)
include pr

theorem weighted (f : ℕ → ℝ) :
    (∑ t ∈ Q ×ˢ Q, f (t.1*t.2)) + (∑ n ∈ squares Q, f n) =
      2 * ∑ n ∈ products Q, f n := by
  have lands (t : ℕ × ℕ) (mem : t ∈ Q ×ˢ Q) : t.1*t.2 ∈ products Q :=
    mem_image_of_mem (fun a : ℕ × ℕ => a.1*a.2) mem
  have eq : squares Q = (products Q).filter (fun n => n ∈ squares Q) := by
    ext n
    rw [mem_filter,and_iff_right_of_imp (fun h => VariableOrbitPairUnique.subset Q h)]
  have diag : (∑ n ∈ squares Q, f n) =
      ∑ n ∈ products Q, if n ∈ squares Q then f n else 0 := by
    rw [←sum_filter,←eq]
  rw [←sum_fiberwise_of_maps_to' lands,diag,←sum_add_distrib,mul_sum]
  refine sum_congr rfl fun n mem => ?_
  have h := multiplicity Q pr mem
  rw [sum_const,nsmul_eq_mul]
  split_ifs at h ⊢ with t
  · rw [show #{u ∈ Q ×ˢ Q | u.1*u.2=n} = 1 from by omega]
    push_cast
    ring
  rw [show #{u ∈ Q ×ˢ Q | u.1*u.2=n} = 2 from by omega]
  simp

theorem size :
    (Q.card:ℝ)^2 + (squares Q).card = 2*((products Q).card:ℝ) := by
  simpa only [sum_const,card_product,nsmul_eq_mul,mul_one,Nat.cast_mul,sq] using
    weighted Q pr (fun _ => 1)

theorem identity {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    VariableOrbitPairResidue.hits Q x + hits (squares Q) x = 2*hits (products Q) x := by
  simpa only [sum_boole,VariableOrbitPairResidue.hits,hits] using
    weighted Q pr (fun n => if (n:ZMod p) = x then 1 else 0)

#print axioms weighted
#print axioms size
#print axioms identity

end
end Proofs.Beal.VariableOrbitPairDiagonal
