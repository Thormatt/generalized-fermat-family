module

public import Proofs.Beal.VariableOrbitPairThirdGuest
public import Proofs.Beal.VariableOrbitPlaneLoss
import Mathlib.Tactic

/-! # Any fixed small power can be used as the index cutoff after decreasing its exponent -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairScale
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
open VariableOrbitPlaneCut (k)

theorem threshold (B : ℕ) (ep : 0<ε) :
    ∃ K : ℕ, 32≤K ∧ B≤K ∧ ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, q≤X → 0<q →
      (q:ℝ)^(1/2-ε) ≤ ((2*k X (u K X)+1:ℕ):ℝ) := by
  obtain ⟨J,j⟩ := exists_nat_gt (max (B:ℝ) (1/(2*ε)))
  have hJ := (le_max_right _ _).trans_lt j
  have bj : B<J := by exact_mod_cast (le_max_left _ _).trans_lt j
  have pos : 0<J := by exact_mod_cast (show (0:ℝ)<J by exact lt_trans (by positivity) hJ)
  have enough : 1 ≤ 2*ε*J := by
    rw [mul_comm]
    exact ((div_lt_iff₀ (by positivity)).mp hJ).le
  have kp : 0<32*J := by omega
  refine ⟨32*J,by omega,by omega,?_⟩
  filter_upwards [(VariableOrbitNearRoot.large (32*J) kp).eventually (eventually_ge_atTop 2)]
    with X large
  intro q le hq
  have lv := VariableOrbitNearRoot.lower (32*J) kp X
  have small : u (32*J) X ^ 32 ≤ X :=
    (Nat.pow_le_pow_right (by omega : 0 < u (32*J) X) (by omega : 32 ≤ 32*J)).trans lv
  exact VariableOrbitNearReal.compare pos enough hq
    (VariableOrbitPlanePower.power pos large lv le hq (VariableOrbitPlaneCut.lower large small))


theorem early (B : ℕ) (ep : 0<ε) : ∃ K : ℕ, 32≤K ∧ B≤K ∧
    ∀ᶠ X : ℕ in atTop, ∀ p : ℕ, ∀ [Fact p.Prime], 2<p → p≤X → Good p (u K X) →
    ∀ Q : Finset ℕ, (∀ q ∈ Q, q.Prime ∧ q≤X) →
      (u K X)^4 * #{q ∈ Q | EarlyFail ε (p,q)} ≤ X := by
  obtain ⟨K,kp,b,h⟩ := threshold B ep
  refine ⟨K,kp,b,?_⟩
  filter_upwards [h,VariableOrbitPlaneLoss.bound K kp] with X cutoff cost
  intro p pr gt le ok Q qr
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (cost p gt le ok Q qr)
  intro q hq
  obtain ⟨mem,_,inst,fail⟩ := mem_filter.mp hq
  obtain ⟨prime,eqn⟩ := qr q mem
  have small := Nat.floor_le_of_le (cutoff q eqn prime.pos)
  exact mem_filter.mpr ⟨mem,inst,fun init => fail fun n lo odd => init n (lo.trans small) odd⟩

#print axioms early

end
end Proofs.Beal.VariableOrbitPairScale
