module

public import Proofs.Beal.VariableOrbitPairHalf
public import Proofs.Beal.VariableOrbitPairScale
public import Proofs.Beal.VariableOrbitPairDiscard
import Mathlib.Tactic

/-! # Uniform control of all odd orders of small index after applying the arithmetic tests -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairPartners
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

def AtIndex (i p q : ℕ) : Prop :=
  ∃ _ : Fact p.Prime, p-1 = i * orderOf (q:ZMod p)

def Rich (ε : ℝ) (v : ℕ) (Q : Finset ℕ) (p : ℕ) : Prop :=
  ∀ i d : ℕ, i≤v → p-1=i*d → Odd d →
    Q.card ≤ 2*v^2 * #{q ∈ Q | Ready ε p q ∧ AtIndex i p q}

theorem combine (big : 10≤v) {r a b c : ℕ} (ab : 3*r ≤ 4*v^2*a)
    (bc : a ≤ b+c) (cost : v^3*c ≤ 2*r) : r ≤ 2*v^2*b := by
  have cc : 4*v^2*c ≤ r := by
    have h : 2*(4*v^2*c) ≤ 2*r := calc
      _ = 8 * (v^2*c) := by ring
      _ ≤ v * (v^2*c) := Nat.mul_le_mul_right _ (by omega)
      _ = v^3*c := by ring
      _ ≤ _ := cost
    omega
  have h := ab.trans (Nat.mul_le_mul_left _ bc)
  rw [mul_add] at h
  nlinarith only [h,cc]

theorem enough [Fact p.Prime] (big : 10≤v) (cap : v^32≤X)
    (qr : ∀ q ∈ Q, q.Prime ∧ q ≤ X) (rc : X ≤ v*Q.card)
    (ok : Typical X v Q p) (early : v^4 * #{q ∈ Q | EarlyFail ε (p,q)} ≤ X) :
    Rich ε v Q p := by
  have pos : 0<v := by omega
  obtain ⟨_,⟨sample,divs⟩,few⟩ := ok
  have dis : Distributed v Q p :=
    ⟨inferInstance, fun _ dvd => VariableOrbitPairApprox.exact_order Q (fun _ h => (qr _ h).1)
      (by omega) cap rc sample divs dvd⟩
  have costs : v^3 * (#{q ∈ Q | ¬Clear p q} + #{q ∈ Q | EarlyFail ε (p,q)}) ≤ 2*Q.card := by
    rw [mul_add,two_mul]
    apply Nat.add_le_add
    · exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos (by decide : 3≤4))).trans few
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [←mul_assoc,←pow_succ']
    exact early.trans rc
  intro i d le eqn odd
  refine combine big (VariableOrbitPairHalf.lower_order (by omega) divs eqn le dis) ?_ costs
  let U := {q ∈ Q | Ready ε p q ∧ AtIndex i p q}
  let A := {q ∈ Q | ¬Clear p q}
  let B := {q ∈ Q | EarlyFail ε (p,q)}
  refine le_trans (card_le_card (t:=U ∪ (A ∪ B)) ?_) ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  intro q hq
  obtain ⟨m,o⟩ := mem_filter.mp hq
  by_cases c : Clear p q
  · by_cases e : EarlyFail ε (p,q)
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨m,e⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨m,⟨⟨inferInstance,o.symm ▸ odd⟩,c.1,e,c.2⟩,
      ⟨inferInstance,by rw [o];exact eqn⟩⟩)
  exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨m,c⟩))

#print axioms enough

end
end Proofs.Beal.VariableOrbitPairPartners
