module

public import Proofs.Beal.VariableOrbitBridgeTotal
import Mathlib.Tactic

/-! # Bound the number of prime moduli with too few primes in the selected classes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBridgeDeficit
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitBridgeFrequencies
open VariableOrbitBridgeVariance (hits total V identity)
open VariableOrbitBridgeSieve (width)
variable {p t : ℕ} {S Q : Finset ℕ}

def count (Q : Finset ℕ) (A : Finset (ZMod p)) :=
  #{n ∈ Q | ((n:ℕ):ZMod p) ∈ A}

theorem deviation [Fact p.Prime] (Q : Finset ℕ) (A : Finset (ZMod p)) :
    ((count Q A:ℝ) - A.card*((Q.card:ℝ)/p))^2 ≤ V Q p := by
  rw [identity]
  let f := fun x : ZMod p => hits Q x - (Q.card:ℝ)/p
  have eq : ∑ x ∈ A, f x = (count Q A:ℝ) - A.card*((Q.card:ℝ)/p) := by
    unfold f count
    rw [sum_sub_distrib,total,sum_const,nsmul_eq_mul]
  rw [← eq]
  have s : A.card≤p := (card_le_univ _).trans_eq (ZMod.card p)
  exact (sq_sum_le_card_mul_sum_sq (s:=A) (f:=f)).trans
    (mul_le_mul (by exact_mod_cast s)
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
      (by positivity) (by positivity))

theorem cost [Fact p.Prime] {A : Finset (ZMod p)} (big : 2≤t)
    (size : t^103 ≤ Q.card) (classes : p ≤ t^2*A.card) (few : count Q A < t^100) :
    (t:ℝ)^200 ≤ V Q p := by
  have h : 2*t^100*p ≤ A.card*Q.card := calc
    _ ≤ t*t^100*(t^2*A.card) := Nat.mul_le_mul (Nat.mul_le_mul_right _ big) classes
    _ = A.card*t^103 := by ring
    _ ≤ A.card*Q.card := Nat.mul_le_mul_left _ size
  have xp : (0:ℝ)<p := by exact_mod_cast (NeZero.pos p)
  have main : 2*(t:ℝ)^100 ≤ A.card*((Q.card:ℝ)/p) := by
    rw [← mul_div_assoc,le_div_iff₀ xp]
    exact_mod_cast h
  have bad : (count Q A:ℝ)<(t:ℝ)^100 := by exact_mod_cast few
  apply le_trans _ (deviation Q A)
  rw [← neg_sq ((count Q A:ℝ) - A.card*((Q.card:ℝ)/p)),show (t:ℝ)^200=((t:ℝ)^100)^2 by ring]
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem deficit (big : 2048≤t) (b : Band (t^64) S) (sub : Q ⊆ range (width t))
    (small : Q.card ≤ t^104) (few : ∀ p ∈ S, (t:ℝ)^200 ≤ V Q p) :
    S.card ≤ t^34 := by
  have z : (S.card:ℝ)*(t:ℝ)^200 ≤ (t:ℝ)^234 := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum few).trans (VariableOrbitBridgeTotal.bound big b sub small)
  rw [show (t:ℝ)^234=(t:ℝ)^34*t^200 by ring] at z
  have tp : (0:ℝ)<t := by positivity
  exact_mod_cast le_of_mul_le_mul_right z (by positivity)

#print axioms cost
#print axioms deficit

end
end Proofs.Beal.VariableOrbitBridgeDeficit
