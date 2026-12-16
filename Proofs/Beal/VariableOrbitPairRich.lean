module

public import Proofs.Beal.VariableOrbitPairPartners
public import Proofs.Beal.VariableOrbitPlaneTypical
import Mathlib.Tactic

/-! # For almost every left prime, many partners at every allowed small index simultaneously -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairRich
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

def Failure (ε : ℝ) (K M N s r X : ℕ) : ℝ :=
  (#{p ∈ primes M s X | ¬Rich ε (u K X) (primes N r X) p}:ℝ) / (primes M s X).card

theorem all (B : ℕ) (ep : 0<ε) : ∃ K : ℕ, 256 ≤ K ∧ B≤K ∧
    ∀ {M N s r : ℕ} [NeZero M] [NeZero N], s.Coprime M → r.Coprime N →
      Tendsto (Failure ε K M N s r) atTop (𝓝 0) := by
  obtain ⟨K,kp,high,early⟩ := VariableOrbitPairScale.early (max 256 B) ep
  have pos : 0<K := by omega
  refine ⟨K,by omega,by omega,?_⟩
  intro M N s r hm hn left right
  have good := VariableOrbitPlaneTypical.bound K pos left
  have lim : Tendsto (fun X => 37/(u K X:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (large K pos))
  have tot := good.add lim
  rw [add_zero] at tot
  refine squeeze_zero' (Eventually.of_forall (fun X => by unfold Failure; positivity)) ?_ tot
  filter_upwards [early,VariableOrbitPairUniform.classes K kp left right,
    scale K pos,(large K pos).eventually (VariableOrbitNearDivisors.power (2*K)),
    eventually_gt_atTop 0] with X e h sc small xp
  obtain ⟨big,cap,lc,rc,reg⟩ := h
  let P := primes M s X
  let Q := primes N r X
  let v := u K X
  have vp : 0<v := by unfold v;omega
  have lp : 0<P.card := Nat.pos_of_mul_pos_left (xp.trans_le lc)
  have pl : ∀ p ∈ P, p.Prime ∧ p≤X :=
    fun _ m => let a := VariableOrbitPlaneBox.mem.mp m; ⟨a.1,a.2.1⟩
  have qr : ∀ q ∈ Q, q.Prime ∧ q≤X :=
    fun _ m => let a := VariableOrbitPlaneBox.mem.mp m; ⟨a.1,a.2.1⟩
  have b := VariableOrbitPairDiscard.bound big
    ((Nat.pow_le_pow_right vp (by omega : 256≤K)).trans sc.1)
    (fun d hd => small d (by have := sc.2;omega)) pl qr lc rc reg
  have z : (#{p ∈ P | ¬Typical X v Q p}:ℝ) / P.card ≤ 37/(v:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm]
    exact_mod_cast (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 4≠0) v)).trans b
  refine le_trans ?_ (add_le_add le_rfl z)
  unfold Failure
  rw [←add_div,←Nat.cast_add]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro p hp
  obtain ⟨m,no⟩ := mem_filter.mp hp
  by_cases ok : Good p v
  · refine mem_union_right _ (mem_filter.mpr ⟨m,fun t => no ?_⟩)
    let _ : Fact p.Prime := ⟨(pl _ m).1⟩
    exact VariableOrbitPairPartners.enough big cap qr rc t (e p t.1 (pl _ m).2 ok Q qr)
  exact mem_union_left _ (mem_filter.mpr ⟨m,ok⟩)

#print axioms all

end
end Proofs.Beal.VariableOrbitPairRich
