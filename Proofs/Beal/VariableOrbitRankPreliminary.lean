module

public import Proofs.Beal.VariableOrbitRankArithmetic
public import Proofs.Beal.VariableOrbitPairIndex
public import Proofs.Beal.VariableOrbitPlaneEscape
import Mathlib.Tactic

/-! # Index-two pairs satisfying the preliminary rank hypotheses -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankPreliminary
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open Filter Finset
open scoped Classical Topology
open VariableOrbitRankArithmetic (Preliminary Tests)
open VariableOrbitPlaneBox (space primes)
open VariableOrbitPairIndexClass (Fits)
open VariableOrbitPairSparse (Ready)
open VariableOrbitPairPartners (AtIndex)
open VariableOrbitReverseReduction (Shift)
open VariableOrbitUniversalCyclotomic (Visible)
variable {X M N s r B p q : ℕ}

theorem preliminary [Fact p.Prime] [Fact q.Prime]
    (big : 32<p) (a : Ready (1/2) p q) (ix : AtIndex 2 p q) :
    Preliminary p q ∧ Shift p q := by
  obtain ⟨h,f,_⟩ := VariableOrbitPairSparse.exact_test a
  have one : 1 ≤ ⌊(q:ℝ)^(1/2-(1/2:ℝ))⌋₊ := by norm_num
  obtain ⟨_,size⟩ := ix
  obtain ⟨_,sh⟩ := a.2.2.2
  exact ⟨⟨h.away,big,h.right,h.degree,size.symm,VariableOrbitPlaneRange.unit a.2.1.2.2.2.2.2.2,
      h.slope,(VariableOrbitRankArithmetic.base_iff h.ne h.odd).mpr (f 1 one odd_one)⟩,sh⟩

def candidates (M N s r X : ℕ) :=
  {x ∈ VariableOrbitPairIndex.candidates (1/2) 2 M N s r X | 32<x.1}

theorem mem (hx : (p,q) ∈ candidates M N s r X) :
    (p,q) ∈ space M N s r X ∧ ∃ (_ : Fact p.Prime) (_ : Fact q.Prime),
      Preliminary p q ∧ Shift p q := by
  obtain ⟨mem,big⟩ := mem_filter.mp hx
  obtain ⟨pairs,a,ix⟩ := mem_filter.mp mem
  let hp : Fact p.Prime := ⟨(VariableOrbitPlaneBox.mem.mp (mem_product.mp pairs).1).1⟩
  let hq : Fact q.Prime := ⟨(VariableOrbitPlaneBox.mem.mp (mem_product.mp pairs).2).1⟩
  exact ⟨pairs,hp,hq,preliminary big a ix⟩

theorem visible [Fact p.Prime] [Fact q.Prime] (a : Preliminary p q)
    (hx : (p,q) ∈ candidates M N s r X) : Visible a.h a.odd := by
  obtain ⟨_,_,_,_,sh⟩ := mem hx
  exact (VariableOrbitUniversalCyclotomic.criterion a.h a.odd).mp sh

theorem loss (M N s r X : ℕ) :
    (VariableOrbitPairIndex.candidates (1/2) 2 M N s r X).card ≤
      (candidates M N s r X).card + 33*1025 := by
  let S := VariableOrbitPairIndex.candidates (1/2) 2 M N s r X
  have small : {x ∈ S | ¬32<x.1} ⊆ range 33 ×ˢ range 1025 := by
    rintro ⟨p,q⟩ hx
    obtain ⟨mem,b⟩ := mem_filter.mp hx
    obtain ⟨_,a,_⟩ := mem_filter.mp mem
    have l : 12*q+9*p≤p^2 := a.2.1.2.2.2.1
    change ¬32<p at b
    have h := Nat.pow_le_pow_left (show p≤32 by omega) 2
    rw [mem_product,mem_range,mem_range]
    omega
  have bound := card_le_card small
  rw [card_product,card_range,card_range] at bound
  have part := card_filter_add_card_filter_not (s:=S) (fun x => 32<x.1)
  unfold candidates
  exact part.ge.trans (Nat.add_le_add_left bound _)

private theorem absorb {u v C : ℕ} (bp : 0<B) (xp : 0<X)
    (buy : 2^(2*B) ≤ X) (pay : (C+C)^(2*B) < X)
    (area : X^(2*(2*B)-1) ≤ u^(2*B)) (loss : u≤v+C) : X^(2*B-1) ≤ v^B := by
  have cv : C≤v := by
    by_contra! bad
    have x : X ≤ X^(2*(2*B)-1) := Nat.le_self_pow (by omega) _
    exact pay.not_ge (x.trans (area.trans (Nat.pow_le_pow_left (show u≤C+C by omega) _)))
  have key : (X^(2*B-1))^2 * X ≤ (v^B)^2 * X := calc
    _ = X^(2*(2*B)-1) := by rw [←pow_mul,←pow_succ];congr 1;omega
    _ ≤ u^(2*B) := area
    _ ≤ (v*2)^(2*B) := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := by
      rw [mul_pow,←pow_mul,mul_comm B 2]
      exact Nat.mul_le_mul_left _ buy
  exact le_of_not_gt (fun lt => (Nat.pow_lt_pow_left lt (by decide : 2≠0)).not_ge
    (Nat.le_of_mul_le_mul_right key xp))

variable [NeZero M] [NeZero N]

theorem bound (bp : 0<B) (left : s.Coprime M) (right : r.Coprime N)
    (fit : Fits 2 M s) :
    ∀ᶠ X : ℕ in atTop, X^(2*B-1) ≤ (candidates M N s r X).card^B := by
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (2^(2*B)),
    eventually_gt_atTop ((33*1025+33*1025)^(2*B)),
    VariableOrbitPairIndex.bound (by norm_num : (0:ℝ)<1/2) (by omega : 0<2*B)
      left right fit] with X xp buy pay area
  exact absorb bp xp buy pay area (loss M N s r X)

theorem three (bp : 0<B) (right : r.Coprime N) :
    ∀ᶠ X : ℕ in atTop, X^(2*B-1) ≤ (candidates 4 N 3 r X).card^B :=
  bound bp (by decide) right (VariableOrbitPairIndexClass.fits (by decide))

open VariableOrbitNearRoot (u large)
open VariableOrbitPairPartners (Rich)

/-- Except for a vanishing proportion of left primes, the same set of candidates
has many partners in every fixed compatible rectangular progression. -/
theorem fibers (B : ℕ) : ∃ K : ℕ, 256≤K ∧ B≤K ∧
    ∀ {M N s r : ℕ} [NeZero M] [NeZero N], s.Coprime M → r.Coprime N → Fits 2 M s →
      Tendsto (fun X : ℕ => (#{p ∈ primes M s X | 2*(u K X)^2 *
        #{q ∈ primes N r X | (p,q) ∈ candidates M N s r X} < (primes N r X).card}:ℝ) /
          (primes M s X).card) atTop (𝓝 0) := by
  obtain ⟨K,kp,kb,rate⟩ := VariableOrbitPairRich.all B (by norm_num : (0:ℝ)<1/2)
  refine ⟨K,kp,kb,?_⟩
  intro M N s r _ _ left right fit
  have tiny : Tendsto (fun X : ℕ => (33:ℝ) / (primes M s X).card) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
      (VariableOrbitPlaneEscape.many left))
  have lim := tiny.add (rate left right)
  rw [add_zero] at lim
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ lim
  filter_upwards [(large K (by omega)).eventually (eventually_ge_atTop 2)] with X high
  let P := primes M s X
  let Q := primes N r X
  let S := {p ∈ P | ¬ Rich (1/2) (u K X) Q p}
  have sub : {p ∈ P | 2*(u K X)^2 * #{q ∈ Q | (p,q) ∈ candidates M N s r X} < Q.card}
      ⊆ range 33 ∪ S := by
    intro p mp
    obtain ⟨pP,low⟩ := mem_filter.mp mp
    by_cases big : 32<p
    · refine mem_union.mpr (.inr (mem_filter.mpr ⟨pP,fun rich => ?_⟩))
      obtain ⟨pr,_,cls⟩ := VariableOrbitPlaneBox.mem.mp pP
      obtain ⟨d,eq,od⟩ := fit p pr cls
      refine low.not_ge ((rich 2 d high eq od).trans
        (Nat.mul_le_mul_left _ (card_le_card ?_)))
      intro q hq
      obtain ⟨qQ,good⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨qQ,mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨pP,qQ⟩,good⟩,big⟩⟩
    exact mem_union.mpr (.inl (mem_range.mpr (by omega)))
  have upper := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at upper
  change _ ≤ (33:ℝ) / P.card + (S.card:ℝ) / P.card
  rw [←add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast upper) (by positivity)

#print axioms fibers
#print axioms preliminary
#print axioms mem
#print axioms visible
#print axioms loss
#print axioms bound
#print axioms three

end
end Proofs.Beal.VariableOrbitRankPreliminary
