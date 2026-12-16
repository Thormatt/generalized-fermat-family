module

public import Proofs.Beal.VariableOrbitPlaneTypical
public import Proofs.Beal.VariableOrbitPlaneLoss
public import Proofs.Beal.VariableOrbitBridgeDiscard
import all Proofs.Beal.VariableOrbitNearDensity
import Mathlib.Tactic

/-! # The moving initial Bernoulli test on a full square of prime pairs -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPlaneDensity
noncomputable section

open Filter Finset
open scoped Classical Topology
open VariableOrbitPlaneBox (primes space)
open VariableOrbitMassPairs (Good)
open VariableOrbitPlaneCut (k)
open VariableOrbitNearRoot (u large lower)
open VariableOrbitReverseRange (Initial)
set_option maxHeartbeats 1800000

def Bad (K X : ℕ) (x : ℕ × ℕ) : Prop :=
  ∃ (_ : Fact x.1.Prime) (_ : Fact x.2.Prime), ¬ Initial x.1 x.2 (2*k X (u K X)+1)

private theorem rate (K : ℕ) (pos : 32 ≤ K) {M N s r : ℕ} [NeZero M] [NeZero N]
    (left : s.Coprime M) (right : r.Coprime N) :
    ∀ᶠ X : ℕ in atTop,
      (#{x ∈ space M N s r X | Bad K X x}:ℝ)/(space M N s r X).card ≤
        (#{p ∈ primes M s X | ¬Good p (u K X)}:ℝ)/(primes M s X).card +
          1/(u K X:ℝ)^3 + 1/(u K X:ℝ)^3 := by
  have kp : 0 < K := by omega
  filter_upwards [VariableOrbitPlaneLoss.bound K pos,
    VariableOrbitPlaneBox.all K kp left,VariableOrbitPlaneBox.all K kp right,
    (large K kp).eventually (eventually_gt_atTop 0),eventually_gt_atTop 0]
    with X row pl qr uv xp
  let P := primes M s X
  let Q := primes N r X
  have lc : (u K X)^3 ≤ P.card := by
    apply Nat.le_of_mul_le_mul_left _ uv
    rw [←pow_succ']
    exact (Nat.pow_le_pow_right uv (by omega : 4 ≤ K)).trans ((lower K kp X).trans pl)
  have hp : 0 < P.card := lt_of_lt_of_le (by positivity) lc
  have hq : 0 < Q.card := Nat.pos_of_ne_zero fun z => by
    change X ≤ u K X * Q.card at qr
    rw [z,mul_zero] at qr
    omega
  let B := {p ∈ P | ¬Good p (u K X)}
  let T := {x ∈ P ×ˢ Q | (2 < x.1 ∧ Good x.1 (u K X)) ∧ Bad K X x}
  have sub : {x ∈ P ×ˢ Q | Bad K X x} ⊆ (insert 2 B ×ˢ Q) ∪ T := by
    intro x hx
    obtain ⟨i,bad⟩ := mem_filter.mp hx
    obtain ⟨a,b⟩ := mem_product.mp i
    by_cases h : 2 < x.1 ∧ Good x.1 (u K X)
    · exact mem_union_right _ (mem_filter.mpr ⟨i,h,bad⟩)
    apply mem_union_left
    refine mem_product.mpr ⟨mem_insert.mpr ?_,b⟩
    have pr := (VariableOrbitPlaneBox.mem.mp a).1.two_le
    by_cases eq : x.1=2
    · exact Or.inl eq
    exact Or.inr (mem_filter.mpr ⟨a,fun g => h ⟨by omega,g⟩⟩)
  have cut : #{x ∈ P ×ˢ Q | Bad K X x} ≤ (B.card+1)*Q.card+T.card := by
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    rw [card_product]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (card_insert_le _ _)) _
  have summed : (u K X)^3*T.card ≤ P.card*Q.card := by
    unfold T
    rw [VariableOrbitBridgeDiscard.rows,mul_sum]
    calc
      _ ≤ ∑ _p ∈ P, Q.card := by
        apply sum_le_sum
        intro p mem
        obtain ⟨pr,le,_⟩ := VariableOrbitPlaneBox.mem.mp mem
        let _ : Fact p.Prime := ⟨pr⟩
        by_cases ok : 2 < p ∧ Good p (u K X)
        · have ex := row p ok.1 le ok.2 Q fun q hq => by
            obtain ⟨prime,hi,_⟩ := VariableOrbitPlaneBox.mem.mp hq
            exact ⟨prime,hi⟩
          apply Nat.le_of_mul_le_mul_left _ uv
          rw [←mul_assoc,←pow_succ']
          refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (ex.trans qr)
          intro q hq
          obtain ⟨m,_,_,hq',fail⟩ := mem_filter.mp hq
          exact mem_filter.mpr ⟨m,hq',fail⟩
        · simp [ok]
      _ = _ := by rw [sum_const,smul_eq_mul]
  rw [space,card_product,Nat.cast_mul]
  refine (VariableOrbitNearDensity.divide hp hq uv cut summed).trans ?_
  rw [Nat.cast_add,Nat.cast_one,add_div]
  exact add_le_add_left (add_le_add_right (one_div_le_one_div_of_le (by positivity)
    (show ((u K X:ℝ)^3) ≤ P.card by exact_mod_cast lc)) _) _

theorem bound (K : ℕ) (pos : 32 ≤ K) {M N s r : ℕ} [NeZero M] [NeZero N]
    (left : s.Coprime M) (right : r.Coprime N) :
    Tendsto (fun X => (#{x ∈ space M N s r X | Bad K X x}:ℝ) /
      (space M N s r X).card) atTop (𝓝 0) := by
  have kp : 0 < K := by omega
  have v : Tendsto (fun X => 1/(u K X:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (large K kp))
  have upper := ((VariableOrbitPlaneTypical.bound K kp left).add (v.pow 3)).add (v.pow 3)
  simp only [div_pow,one_pow,zero_pow (by decide : 3≠0),add_zero] at upper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    (Eventually.of_forall fun _ => div_nonneg (by positivity) (by positivity))
    (rate K pos left right)

#print axioms bound

end
end Proofs.Beal.VariableOrbitPlaneDensity
