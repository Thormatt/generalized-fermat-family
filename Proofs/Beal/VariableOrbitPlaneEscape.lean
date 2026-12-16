module

public import Proofs.Beal.VariableOrbitPlaneJoint
import Mathlib.Tactic

/-! # A positive upper proportion gives unbounded pairs outside a negligible set -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPlaneEscape
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Filter Finset
open scoped Classical Topology
open VariableOrbitNearRoot (u large lower)
open VariableOrbitPlaneBox (space primes)
open VariableOrbitPlaneThin (Clean)
variable {M N s r : ℕ} [NeZero M] [NeZero N]

def Rare (M N s r : ℕ) (F : ℕ × ℕ → Prop) [DecidablePred F] : Prop :=
  Tendsto (fun X => (#{x ∈ space M N s r X | F x}:ℝ) /
    (space M N s r X).card) atTop (𝓝 0)

omit [NeZero M] [NeZero N] in
theorem Rare.sub {F G : ℕ × ℕ → Prop} [DecidablePred F] [DecidablePred G] (h : Rare M N s r G)
    (incl : ∀ x, F x → G x) : Rare M N s r F := by
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ h
  refine Eventually.of_forall fun X => div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,incl x (mem_filter.mp hx).2⟩

omit [NeZero M] [NeZero N] in
theorem Rare.union {F G : ℕ × ℕ → Prop} [DecidablePred F] [DecidablePred G] (h : Rare M N s r F) (g : Rare M N s r G) :
    Rare M N s r (fun x => F x ∨ G x) := by
  unfold Rare at *
  have upper := h.add g
  rw [add_zero] at upper
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ upper
  refine Eventually.of_forall fun X => ?_
  rw [←add_div,←Nat.cast_add,filter_or]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_union_le _ _)) (by positivity)

theorem many (left : s.Coprime M) : Tendsto (fun X => (primes M s X).card) atTop atTop := by
  have pos : 0<2 := by decide
  refine tendsto_atTop_mono' atTop ?_ (large 2 pos)
  filter_upwards [VariableOrbitPlaneBox.all 2 pos left,
    (large 2 pos).eventually (eventually_gt_atTop 0)] with X h big
  have sq := (lower 2 pos X).trans h
  rw [pow_two] at sq
  exact Nat.le_of_mul_le_mul_left sq big

theorem tiny (left : s.Coprime M) (right : r.Coprime N) (n : ℕ) :
    Rare M N s r (fun x => x.1≤n ∧ x.2≤n) := by
  have lim : Tendsto (fun X => (space M N s r X).card) atTop atTop := by
    simp only [space,card_product]
    exact (many left).atTop_mul_atTop₀ (many right)
  have upper : Tendsto (fun X => (((n+1)*(n+1):ℕ):ℝ)/(space M N s r X).card)
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp lim)
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ upper
  refine Eventually.of_forall fun X => div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
  have eq : (n+1)*(n+1) = (Finset.range (n+1) ×ˢ Finset.range (n+1)).card := by simp
  rw [eq]
  apply card_le_card
  intro x hx
  obtain ⟨_,a,b⟩ := mem_filter.mp hx
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le a),mem_range.mpr (Nat.lt_succ_of_le b)⟩

set_option maxHeartbeats 2300000 in
theorem escape (left : s.Coprime M) (right : r.Coprime N) {F G : ℕ × ℕ → Prop} [DecidablePred F] [DecidablePred G]
    (freq : ¬ Rare M N s r F) (bad : Rare M N s r (fun x => ¬G x)) (n : ℕ) :
    ∃ p q : ℕ, n<p ∧ n<q ∧ p.Prime ∧ q.Prime ∧ p ≡ s [MOD M] ∧ q ≡ r [MOD N] ∧
      F (p,q) ∧ G (p,q) := by
  have esc : Rare M N s r (fun x => ¬Clean x.1 x.2) := VariableOrbitPlaneThin.bound left right
  have lim := (bad.union (esc.union (tiny left right (n^2)) ))
  by_contra no
  apply freq
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ lim
  refine Eventually.of_forall fun X => div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
  rintro ⟨p,q⟩ hx
  obtain ⟨mem,f⟩ := mem_filter.mp hx
  obtain ⟨pr,_,a⟩ := VariableOrbitPlaneBox.mem.mp (mem_product.mp mem).1
  obtain ⟨qr,_,b⟩ := VariableOrbitPlaneBox.mem.mp (mem_product.mp mem).2
  refine mem_filter.mpr ⟨mem,?_⟩
  change ¬G (p,q) ∨ ¬ Clean p q ∨ p≤n^2 ∧ q≤n^2
  by_cases g : G (p,q)
  · by_cases c : Clean p q
    · refine Or.inr (Or.inr ?_)
      obtain ⟨_,_,_,l,r',_⟩ := c
      rcases le_or_gt p n with pl|pl
      · have := Nat.pow_le_pow_left pl 2
        omega
      rcases le_or_gt q n with ql|ql
      · have := Nat.pow_le_pow_left ql 2
        omega
      exact False.elim (no ⟨p,q,pl,ql,pr,qr,a,b,f,g⟩)
    exact Or.inr (Or.inl c)
  exact Or.inl g

#print axioms escape

end
end Proofs.Beal.VariableOrbitPlaneEscape
