module

public import Proofs.Beal.VariableOrbitPairMass
import Mathlib.Tactic

/-! # Near quadratic growth at any fixed even index in reduced prime progressions -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairIndex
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

open VariableOrbitPairMass (selected)
open VariableOrbitPairRich (Failure)

def candidates (ε : ℝ) (i M N s r X : ℕ) :=
  selected ε i (primes M s X) (primes N r X)

theorem bound (ep : 0<ε) (bp : 0<B) (left : s.Coprime M) (right : r.Coprime N)
    (fit : Fits i M s) :
    ∀ᶠ X : ℕ in atTop, X^(2*B-1) ≤ (candidates ε i M N s r X).card^B := by
  obtain ⟨K,kp,kb,rate⟩ := VariableOrbitPairRich.all (6*B) ep
  have pos : 0<K := by omega
  filter_upwards [(rate left right).eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2)),
      (large K pos).eventually (eventually_ge_atTop i),
      VariableOrbitPairUniform.classes K (by omega) left right,eventually_gt_atTop 0]
      with X h iv t xp
  obtain ⟨big,_,lc,rc,_⟩ := t
  have vp : 0<u K X := by omega
  have cap := (Nat.pow_le_pow_right vp kb).trans (lower K pos X)
  refine VariableOrbitPairMass.power (by omega) bp cap
    (VariableOrbitPairMass.area iv lc rc ?_ ?_)
  · intro p mp
    obtain ⟨pr,_,cls⟩ := VariableOrbitPlaneBox.mem.mp mp
    exact fit p pr cls
  have lp := Nat.pos_of_mul_pos_left (xp.trans_le lc)
  change Failure ε K M N s r X < 1/2 at h
  unfold Failure at h
  rw [div_lt_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm] at h
  exact_mod_cast h.le

theorem even (ep : 0<ε) (bp : 0<B) (hi : 0 < i) (ei : Even i) (right : r.Coprime N) :
    ∀ᶠ X : ℕ in atTop, X^(2*B-1) ≤ (candidates ε i (2*i) N (i+1) r X).card^B := by
  let _ : NeZero (2*i) := ⟨by omega⟩
  exact bound ep bp (VariableOrbitPairIndexClass.cop ei) right
    (VariableOrbitPairIndexClass.fits hi)

#print axioms bound
#print axioms even

end
end Proofs.Beal.VariableOrbitPairIndex
