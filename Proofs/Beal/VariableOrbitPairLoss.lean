module

public import Proofs.Beal.VariableOrbitPairThirdGuest
import Mathlib.Tactic

/-! # The size, residue and visibility exceptions at a larger power of the index cutoff -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairLoss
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

def Clear (p q : ℕ) : Prop := Clean p q ∧ Pass p q

theorem loss (big : 2≤v) (cap : v^256≤X) (few : ∀ d : ℕ, d≤X → d.divisors.card ≤ v)
    (pl : ∀ p ∈ P, p.Prime ∧ p ≤ X) (qr : ∀ q ∈ Q, q.Prime ∧ q ≤ X)
    (lc : X ≤ v*P.card) (rc : X ≤ v*Q.card) :
    v^8 * #{x ∈ P ×ˢ Q | ¬ Clear x.1 x.2} ≤ 35*(P ×ˢ Q).card := by
  have pos : 0<v := by omega
  have le : v≤v^8 := Nat.le_self_pow (by decide) _
  have cap' : (v^8)^32 ≤ X := by rw [←pow_mul]; exact cap
  have a := lc.trans (Nat.mul_le_mul_right _ le)
  have b := rc.trans (Nat.mul_le_mul_right _ le)
  have vis := VariableOrbitCancelHigh.rate (X:=X) (v:=v^8) P Q qr
    (fun _ _ gt hi => VariableOrbitCancelUniform.bound gt hi (by omega) _)
    (by omega) cap' (fun d hd => (few d hd).trans le) pl a b
  have l : 0<X := (Nat.pow_pos pos).trans_le cap
  have lp := Nat.pos_of_mul_pos_left (l.trans_le lc)
  have rp := Nat.pos_of_mul_pos_left (l.trans_le rc)
  have total : 0 < (P ×ˢ Q).card := by rw [card_product];positivity
  have small := VariableOrbitPlaneThin.rate (X:=X) (v:=v^8) (P:=P) (Q:=Q)
    (by omega) ((Nat.pow_le_pow_right (by omega) (by decide : 4≤32)).trans cap')
    (fun _ h => (pl _ h).2) (fun _ h => (qr _ h).2) a b
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm] at small
  have line : v^8 * #{x ∈ P ×ˢ Q | ¬ Clean x.1 x.2} ≤ 32*(P ×ˢ Q).card := by
    exact_mod_cast small
  have sub : {x ∈ P ×ˢ Q | ¬ Clear x.1 x.2} ⊆
      {x ∈ P ×ˢ Q | ¬ Clean x.1 x.2} ∪ {x ∈ P ×ˢ Q | ¬ Pass x.1 x.2} := by
    intro x hx
    obtain ⟨m,no⟩ := mem_filter.mp hx
    by_cases c : Clean x.1 x.2
    · exact mem_union_right _ (mem_filter.mpr ⟨m,fun z => no ⟨c,z⟩⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨m,c⟩)
  refine (Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le _ _))).trans ?_
  rw [mul_add]
  omega

#print axioms loss

end
end Proofs.Beal.VariableOrbitPairLoss
