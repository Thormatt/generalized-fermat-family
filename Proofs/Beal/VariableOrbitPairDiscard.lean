module

public import Proofs.Beal.VariableOrbitPairLoss
import Mathlib.Tactic

/-! # Uniform visibility and size control outside a small set of left primes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairDiscard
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

def Few (v : ℕ) (Q : Finset ℕ) (p : ℕ) : Prop :=
  v^4 * #{q ∈ Q | ¬Clear p q} ≤ Q.card

theorem discard (qp : 0<Q.card)
    (cost : v^8 * #{x ∈ P ×ˢ Q | ¬ Clear x.1 x.2} ≤ 35*(P ×ˢ Q).card) :
    v^4 * #{p ∈ P | ¬ Few v Q p} ≤ 35*P.card := by
  let E := {p ∈ P | ¬ Few v Q p}
  let f := fun p => #{q ∈ Q | ¬Clear p q}
  have a : E.card * Q.card ≤ v^4 * #{x ∈ P ×ˢ Q | ¬ Clear x.1 x.2} := calc
    _ = ∑ _p ∈ E, Q.card := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ p ∈ E, v^4 * f p := by
      exact sum_le_sum fun p hp => (lt_of_not_ge (mem_filter.mp hp).2).le
    _ ≤ ∑ p ∈ P, v^4 * f p := sum_le_sum_of_subset (filter_subset _ _)
    _ = _ := by rw [VariableOrbitBridgeDiscard.rows, mul_sum]
  apply Nat.le_of_mul_le_mul_right _ qp
  rw [card_product] at cost
  calc
    _ = v^4 * (E.card * Q.card) := by rw [mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ a
    _ = v^8 * #{x ∈ P ×ˢ Q | ¬ Clear x.1 x.2} := by rw [←mul_assoc,←pow_add]
    _ ≤ _ := by rw [mul_assoc 35];exact cost

def Typical (X v : ℕ) (Q : Finset ℕ) (p : ℕ) : Prop :=
  2<p ∧ Sample X v Q p ∧ Few v Q p

theorem bound (big : 10≤v) (cap : v^256 ≤ X)
    (few : ∀ d : ℕ, d≤X → d.divisors.card ≤ v)
    (pl : ∀ p ∈ P, p.Prime ∧ p ≤ X) (qr : ∀ q ∈ Q, q.Prime ∧ q ≤ X)
    (lc : X ≤ v*P.card) (rc : X ≤ v*Q.card)
    (regular : #{p ∈ P | ¬Sample X v Q p} ≤ v^26) :
    v^4 * #{p ∈ P | ¬Typical X v Q p} ≤ 37*P.card := by
  have pos : 0<v := by omega
  have xp : 0<X := (Nat.pow_pos pos).trans_le cap
  have qp := Nat.pos_of_mul_pos_left (xp.trans_le rc)
  have d := discard qp (VariableOrbitPairLoss.loss (by omega) cap few pl qr lc rc)
  have r : v^4 * v^26 ≤ P.card := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [←pow_add,←pow_succ']
    exact (Nat.pow_le_pow_right pos (by decide : 4+26+1≤256)).trans (cap.trans lc)
  have h : v^4 * #{p ∈ P | ¬Sample X v Q p} ≤ P.card :=
    (Nat.mul_le_mul_left _ regular).trans r
  have l : v^4 * (range 3).card ≤ P.card := by
    rw [card_range]
    exact (Nat.mul_le_mul_left _ ((by omega : 3≤v).trans (Nat.le_self_pow (by decide) _))).trans r
  have sub : {p ∈ P | ¬Typical X v Q p} ⊆
      range 3 ∪ {p ∈ P | ¬Sample X v Q p} ∪ {p ∈ P | ¬Few v Q p} := by
    intro p hp
    obtain ⟨m,no⟩ := mem_filter.mp hp
    by_cases hi : 2<p
    · by_cases ok : Sample X v Q p
      · exact mem_union_right _ (mem_filter.mpr ⟨m,fun y => no ⟨hi,ok,y⟩⟩)
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨m,ok⟩))
    exact mem_union_left _ (mem_union_left _ (mem_range.mpr (by omega)))
  refine (Nat.mul_le_mul_left _ ((card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _)))).trans ?_
  rw [mul_add,mul_add]
  omega

#print axioms bound

end
end Proofs.Beal.VariableOrbitPairDiscard
