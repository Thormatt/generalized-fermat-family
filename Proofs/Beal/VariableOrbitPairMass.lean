module

public import Proofs.Beal.VariableOrbitPairIndexClass
import Mathlib.Tactic

/-! # Lower bound for ordered pairs with a fixed index and all preliminary tests -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairMass
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Filter Finset
open scoped Classical Topology
open VariableOrbitNearRoot (u large lower scale)
open VariableOrbitPlaneBox (space primes)
open VariableOrbitPairUniform (Sample)
open VariableOrbitPairSparse (Sound Ready)
open VariableOrbitPairJoint (Distributed)
open VariableOrbitPlaneThin (Clean)
open VariableOrbitNearFraction (EarlyFail)
open VariableOrbitCancelDensity (Pass)
open VariableOrbitMassPairs (Good)
variable {X v K M N s r i d p : ℕ} {P Q : Finset ℕ} {ε : ℝ}
variable [NeZero M] [NeZero N]
set_option maxHeartbeats 2400000
open VariableOrbitPairLoss (Clear)
open VariableOrbitPairDiscard (Typical)
open VariableOrbitPairPartners (AtIndex Rich)
open VariableOrbitPairIndexClass (Fits)
variable {B : ℕ}

def selected (ε : ℝ) (i : ℕ) (P Q : Finset ℕ) : Finset (ℕ × ℕ) :=
  {x ∈ P ×ˢ Q | Ready ε x.1 x.2 ∧ AtIndex i x.1 x.2}

theorem area (le : i≤v) (lc : X ≤ v*P.card) (rc : X ≤ v*Q.card)
    (fit : ∀ p ∈ P, ∃ d : ℕ, p-1=i*d ∧ Odd d)
    (many : 2*#{p ∈ P | ¬Rich ε v Q p} ≤ P.card) :
    X^2 ≤ 4*v^4 * (selected ε i P Q).card := by
  let S := {p ∈ P | Rich ε v Q p}
  have h : P.card ≤ 2*S.card := by
    have t := card_filter_add_card_filter_not (s:=P) (Rich ε v Q)
    change S.card + #{p ∈ P | ¬Rich ε v Q p} = P.card at t
    omega
  have total : S.card * Q.card ≤ 2*v^2*(selected ε i P Q).card := by
    rw [selected, VariableOrbitBridgeDiscard.rows,mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset (show S ⊆ P from filter_subset _ _))
    rw [←smul_eq_mul,←sum_const]
    apply sum_le_sum
    intro p hp
    obtain ⟨m,rich⟩ := mem_filter.mp hp
    obtain ⟨d,eqn,odd⟩ := fit p m
    exact rich i d le eqn odd
  calc
    _ ≤ (v*(2*S.card)) * (v*Q.card) := by
      rw [pow_two]
      exact Nat.mul_le_mul (lc.trans (Nat.mul_le_mul_left _ h)) rc
    _ = 2*v^2 * (S.card*Q.card) := by ring
    _ ≤ 2*v^2 * (2*v^2*(selected ε i P Q).card) := Nat.mul_le_mul_left _ total
    _ = _ := by ring

theorem power {C : ℕ} (big : 2≤v) (bp : 0<B) (cap : v^(6*B) ≤ X)
    (cost : X^2 ≤ 4*v^4*C) : X^(2*B-1) ≤ C^B := by
  have vp : 0<v := by omega
  have xp : 0<X := (Nat.pow_pos vp).trans_le cap
  have small : (4*v^4)^B ≤ X := by
    rw [pow_mul] at cap
    apply le_trans _ cap
    apply Nat.pow_le_pow_left
    conv_rhs => rw [show 6=2+4 by rfl,pow_add]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  apply Nat.le_of_mul_le_mul_left _ xp
  rw [←pow_succ', Nat.sub_add_cancel (by omega : 1≤2*B),pow_mul]
  refine (Nat.pow_le_pow_left cost B).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ small

#print axioms area
#print axioms power

end
end Proofs.Beal.VariableOrbitPairMass
