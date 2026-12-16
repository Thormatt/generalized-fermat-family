module

public import Proofs.Beal.VariableOrbitCancelDensity
public import Proofs.Beal.VariableOrbitPlaneAudit
import Mathlib.Tactic

/-! # A typical pair needs only the late rows in its unique odd-order orientation -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCancelJoint
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Filter Finset
open scoped Classical Topology
open VariableOrbitPlaneBox (space)
open VariableOrbitPlaneThin (Clean)
open VariableOrbitNearFraction (EarlyFail)
open VariableOrbitShiftChecklist (Range)
open VariableOrbitShiftGCD (Pass)
open VariableOrbitReverseRange (Initial)
open VariableOrbitReverseReduction (Late Shift)
variable {M N s r : ℕ} [NeZero M] [NeZero N] {ε : ℝ}
open VariableOrbitPlaneJoint (Ready Chosen)
open VariableOrbitRayAuxArtin (Laws)
open VariableOrbitShiftLateLift (Divisible)
open VariableMultiples (Excluded)
open VariableOrbitPlaneEscape (Rare escape)
open VariableOrbitShiftLong (Short)
local notation "V" => VariableOrbitCancelDensity.Pass
set_option maxHeartbeats 2600000

def Active (ε : ℝ) (p q : ℕ) : Prop :=
  Ready ε p q ∧ V p q ∧ V q p ∧
    ∃ (_ : Fact p.Prime) (_ : Fact q.Prime),
      (Pass p q ↔ Late p q ⌊(q:ℝ)^(1/2-ε)⌋₊) ∧
      (Short p q ↔ Late p q ⌊(q:ℝ)^(1/2-ε)⌋₊)

def Good (ε : ℝ) (x : ℕ × ℕ) : Prop :=
  Active ε x.1 x.2 ∨ Active ε x.2 x.1

theorem activate {p q : ℕ} (sel : Ready ε p q) (vp : V p q) (vq : V q p) : Active ε p q := by
  refine ⟨sel,vp,vq,?_⟩
  obtain ⟨hp,hq,_,h,_,_,_,eq⟩ := sel
  let _ : Fact p.Prime := hp
  let _ : Fact q.Prime := hq
  obtain ⟨_,vis⟩ := vp
  have full := eq.trans (and_iff_left vis)
  refine ⟨hp,hq,full,Iff.trans ?_ full⟩
  have ok := (VariableOrbitUniversalCyclotomic.criterion h.away h.odd).mp vis
  rw [VariableOrbitShiftGCD.rows h,and_iff_left ok,
    ←VariableOrbitBernoulliLinear.criterion h.ne h.away.odd h.odd]
  constructor
  · rintro ⟨g,test⟩
    exact ((VariableOrbitUniversalPolynomial.gcd_criterion h.ne h.away.odd h.odd g).mp test).2
  intro lin
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hg
  exact ⟨g,(VariableOrbitUniversalPolynomial.gcd_criterion h.ne h.away.odd h.odd g).mpr ⟨hg,lin⟩⟩

theorem both (left : s.Coprime M) (right : r.Coprime N) :
    Rare M N s r (fun x => ¬V x.1 x.2 ∨ ¬V x.2 x.1) := by
  have upper := (VariableOrbitCancelDensity.bound left right).add
    (VariableOrbitCancelDensity.bound right left)
  rw [add_zero] at upper
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ upper
  refine Eventually.of_forall fun X => ?_
  have eq : (space N M r s X).card = (space M N s r X).card := by
    rw [space,space,card_product,card_product,Nat.mul_comm]
  rw [eq,←add_div,←Nat.cast_add]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
  rw [filter_or]
  refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  refine card_le_card_of_injOn Prod.swap ?_ ?_
  · intro x hx
    obtain ⟨mem,bad⟩ := mem_filter.mp hx
    obtain ⟨p,q⟩ := mem_product.mp mem
    exact mem_filter.mpr ⟨mem_product.mpr ⟨q,p⟩,bad⟩
  intro x _ y _ h
  simpa only [Prod.swap_swap] using congrArg Prod.swap h

theorem bound (ep : 0<ε) (left : s.Coprime M) (right : r.Coprime N)
    (m : 4 ∣ M) (n : 4 ∣ N) (a : s%4=3) (b : r%4=3) :
    Rare M N s r (fun x => ¬ Good ε x) := by
  have exc : Rare M N s r (fun x => ¬Chosen ε x) :=
    VariableOrbitPlaneJoint.bound ep left right m n a b
  apply (exc.union (both left right)).sub
  intro x bad
  by_contra! h
  obtain ⟨sel,vp,vq⟩ := h
  rcases sel with s|s
  · exact bad (Or.inl (activate s vp vq))
  exact bad (Or.inr (activate s vq vp))

#print axioms activate
#print axioms both
#print axioms bound

end
end Proofs.Beal.VariableOrbitCancelJoint
