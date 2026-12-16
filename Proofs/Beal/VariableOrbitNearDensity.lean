module

public import Proofs.Beal.VariableOrbitNearTypical
public import Proofs.Beal.VariableOrbitNearExtend
public import Proofs.Beal.VariableOrbitBridgeDiscard
import Mathlib.Tactic

/-! # Initial Bernoulli rows for almost all pairs in two fixed reduced progressions -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitNearDensity
noncomputable section

open Filter
open Finset hiding box
open scoped Classical Topology
open VariableOrbitShiftBoxes (box)
open VariableOrbitBridgePrimes (allBox)
open VariableOrbitMassPairs (Good)
open VariableOrbitNearInitial (k)
open VariableOrbitNearRoot (u large scale)
open VariableOrbitReverseRange (Initial)
set_option maxHeartbeats 1600000

def space (M N s r t : ℕ) : Finset (ℕ × ℕ) :=
  box M s (t^64) ×ˢ box N r (t^104)

def Bad (K t : ℕ) (x : ℕ × ℕ) : Prop :=
  ∃ (_ : Fact x.1.Prime) (_ : Fact x.2.Prime), ¬ Initial x.1 x.2 (2*k t (u K t)+1)

private theorem divide {a b p q n v : ℕ} (hp : 0<p) (hq : 0<q) (hv : 0<v)
    (split : a ≤ b*q+n) (few : v^3*n ≤ p*q) :
    (a:ℝ)/(p*q) ≤ (b:ℝ)/p + 1/(v:ℝ)^3 := by
  have pp : (0:ℝ)<p := by positivity
  have sm : (n:ℝ) ≤ (1/(v:ℝ)^3)*(p*q) := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast few
  rw [div_le_iff₀ (by positivity),add_mul,← mul_assoc,div_mul_cancel₀ _ pp.ne']
  exact (show (a:ℝ) ≤ (b:ℝ)*q+n by exact_mod_cast split).trans (add_le_add_right sm _)

/-- The right set may be chosen independently within its interval, provided it is large enough. -/
theorem rate (K : ℕ) (pos : 0<K) :
    ∀ᶠ t : ℕ in atTop, ∀ P Q : Finset ℕ,
      P ⊆ allBox (t^64) → Q ⊆ allBox (t^104) →
      0 < P.card → t^104 ≤ u K t*Q.card →
      (#{x ∈ P ×ˢ Q | Bad K t x}:ℝ)/(P ×ˢ Q).card ≤
        (#{p ∈ P | ¬Good p (u K t)}:ℝ)/P.card + 1/(u K t:ℝ)^3 := by
  filter_upwards [(large K pos).eventually (VariableOrbitNearExtend.bound K pos),
    scale K pos, (large K pos).eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with t row sc uv tp
  intro P Q pl qr hp many
  have hq : 0 < Q.card := Nat.pos_of_ne_zero fun z => by
    rw [z,mul_zero] at many
    exact (show 0<t^104 by positivity).not_ge many
  let B := {p ∈ P | ¬Good p (u K t)}
  let T := {x ∈ P ×ˢ Q | Good x.1 (u K t) ∧ Bad K t x}
  have sub : {x ∈ P ×ˢ Q | Bad K t x} ⊆ (B ×ˢ Q) ∪ T := by
    intro x hx
    obtain ⟨i,bad⟩ := mem_filter.mp hx
    obtain ⟨a,b⟩ := mem_product.mp i
    by_cases h : Good x.1 (u K t)
    · exact mem_union_right _ (mem_filter.mpr ⟨i,h,bad⟩)
    exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨a,h⟩,b⟩)
  have cut := (card_le_card sub).trans (card_union_le _ _)
  rw [card_product] at cut
  rw [card_product,Nat.cast_mul]
  refine divide hp hq uv cut ?_
  unfold T
  rw [VariableOrbitBridgeDiscard.rows,mul_sum]
  calc
    _ ≤ ∑ _p ∈ P, Q.card := by
      apply sum_le_sum
      intro p mem
      let _ : Fact p.Prime := ⟨(mem_filter.mp (pl mem)).2⟩
      by_cases ok : Good p (u K t)
      · have ex := row t sc.1 sc.2 p (pl mem) ok
        apply Nat.le_of_mul_le_mul_left _ uv
        rw [← mul_assoc,← pow_succ']
        refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (ex.trans many)
        intro q hq
        obtain ⟨m,_,_,hq',fail⟩ := mem_filter.mp hq
        exact mem_filter.mpr ⟨qr m,hq',fail⟩
      · simp [ok]
    _ = _ := by rw [sum_const,smul_eq_mul]

theorem bound (K : ℕ) (pos : 0<K) {M N s r : ℕ} [NeZero M] [NeZero N]
    (left : s.Coprime M) (right : r.Coprime N) :
    Tendsto (fun t => (#{x ∈ space M N s r t | Bad K t x}:ℝ) /
      (space M N s r t).card) atTop (𝓝 0) := by
  have rightLim : Tendsto (fun t => 1/(u K t:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (large K pos))
  have upper := (VariableOrbitNearTypical.bound K pos left).add (rightLim.pow 3)
  simp only [div_pow,one_pow,zero_pow (by decide : 3≠0),add_zero] at upper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper ?_ ?_
  · exact Eventually.of_forall fun t => div_nonneg (by positivity) (by positivity)
  filter_upwards [rate K pos, VariableOrbitNearClasses.all K pos right 104 (by decide),
    VariableOrbitShiftBoxes.bound left 63,eventually_gt_atTop 0] with t h many p tp
  exact h (box M s (t^64)) (box N r (t^104)) (filter_subset _ _) (filter_subset _ _)
    (lt_of_lt_of_le (by positivity : 0<t^63) p) many

#print axioms rate
#print axioms bound

end
end Proofs.Beal.VariableOrbitNearDensity
