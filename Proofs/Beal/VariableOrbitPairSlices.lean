module

public import Proofs.Beal.VariableOrbitPairRatio
public import Proofs.Beal.VariableOrbitPairUniform
public import Proofs.Beal.VariableOrbitBridgeDiscard
import Mathlib.Tactic

/-! # From uniform estimates on almost all vertical slices to a prime-pair proportion -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairSlices
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Filter Finset
open scoped Classical Topology
open VariableOrbitNearRoot (u large lower scale)
open VariableOrbitPairResidue (spread)
open VariableOrbitPlaneBox (space primes)
open VariableOrbitBridgeVariance (V)
open VariableOrbitPairUnique (products squares)
variable {X v K M N s r : ℕ} {P Q : Finset ℕ}
set_option maxHeartbeats 2200000
open VariableOrbitPairExceptional (Regular)
open VariableOrbitMassPairs (Good)
variable [NeZero M] [NeZero N]
open VariableOrbitPairRatio (share)
open VariableOrbitPairUniform (Sample)

theorem size (vp : 1≤v) (low : v^32 ≤ X) (big : X ≤ v * P.card) :
    v^31 ≤ P.card := by
  apply Nat.le_of_mul_le_mul_left _ vp
  rw [←pow_succ']
  exact low.trans big

theorem bound (F : ℕ → ℕ → Prop) (t : ℝ) (lo : 0≤t) (hi : t≤1)
    (vp : 1≤v) (low : v^32 ≤ X) (lp : X ≤ v * P.card) (lq : X ≤ v * Q.card)
    (few : #{p ∈ P | ¬Sample X v Q p} ≤ v^26)
    (row : ∀ p ∈ P, Sample X v Q p →
      |(#{q ∈ Q | F p q}:ℝ) - t*Q.card| ≤ 2*Q.card/(v:ℝ)^4) :
    |(#{x ∈ P ×ˢ Q | F x.1 x.2}:ℝ)/(P ×ˢ Q).card - t| ≤ 3/(v:ℝ)^4 := by
  let B := {p ∈ P | ¬Sample X v Q p}
  let A := fun p : ℕ => (#{q ∈ Q | F p q}:ℝ)
  have pp : 0<P.card := lt_of_lt_of_le (by positivity) (size vp low lp)
  have qp : 0<Q.card := lt_of_lt_of_le (by positivity) (size vp low lq)
  have total : (B.card:ℝ)*(v:ℝ)^4 ≤ P.card := by
    exact_mod_cast (Nat.mul_le_mul_right (v^4) few).trans
      (by rw [←pow_add];exact (Nat.pow_le_pow_right vp (by decide : 26+4 ≤ 31)).trans (size vp low lp))
  have cost (p : ℕ) (hp : p ∈ P) :
      |A p - t*Q.card| ≤ 2*Q.card/(v:ℝ)^4 +
        (if ¬Sample X v Q p then (Q.card:ℝ) else 0) := by
    split
    · have c : A p ≤ Q.card := Nat.cast_le.mpr (card_filter_le ..)
      have a : 0 ≤ A p := by unfold A;positivity
      have b : t * Q.card ≤ Q.card := mul_le_of_le_one_left (by positivity) hi
      exact (abs_sub_le_iff.mpr ⟨(sub_le_self _ (by positivity)).trans c,
        (sub_le_self _ a).trans b⟩).trans (le_add_of_nonneg_left (by positivity))
    · rename_i e
      simpa [A] using row p hp (not_not.mp e)
  rw [VariableOrbitBridgeDiscard.rows,Nat.cast_sum,card_product,Nat.cast_mul,
    div_sub' (by positivity : (P.card:ℝ)*Q.card ≠ 0),abs_div,abs_of_pos (by positivity : 0<(P.card:ℝ)*Q.card),
    div_le_iff₀ (by positivity)]
  have eq : (P.card:ℝ)*Q.card*t = ∑ _p ∈ P, t*Q.card := by
    rw [sum_const,nsmul_eq_mul];ring
  rw [eq,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum cost).trans ?_)
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  change (P.card:ℝ)*(2*Q.card/(v:ℝ)^4)+B.card*Q.card ≤ _
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right total (Nat.cast_nonneg (α:=ℝ) Q.card)]

#print axioms bound

end
end Proofs.Beal.VariableOrbitPairSlices
