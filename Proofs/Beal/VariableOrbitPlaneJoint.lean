module

public import Proofs.Beal.VariableOrbitPlaneRange
public import Proofs.Beal.VariableOrbitPlaneMirror
public import Proofs.Beal.VariableOrbitPlaneThin
import Mathlib.Tactic

/-! # A unique orientation on almost all prime pairs in two prescribed classes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPlaneJoint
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

def Ready (ε : ℝ) (p q : ℕ) : Prop :=
  ∃ (_ : Fact p.Prime) (_ : Fact q.Prime), Clean p q ∧ Range p q ∧ ¬Range q p ∧
    Initial p q ⌊(q:ℝ)^(1/2-ε)⌋₊ ∧ Initial q p ⌊(p:ℝ)^(1/2-ε)⌋₊ ∧
    (Pass p q ↔ Late p q ⌊(q:ℝ)^(1/2-ε)⌋₊ ∧ Shift p q)

def Chosen (ε : ℝ) (x : ℕ × ℕ) : Prop :=
  Ready ε x.1 x.2 ∨ Ready ε x.2 x.1

theorem choose {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (clean : Clean p q) (a : p%4=3) (b : q%4=3)
    (i : Initial p q ⌊(q:ℝ)^(1/2-ε)⌋₊) (j : Initial q p ⌊(p:ℝ)^(1/2-ε)⌋₊) :
    Chosen ε (p,q) := by
  have one := VariableOrbitPlaneRange.unique clean a b
  by_cases h : Range q p
  · have c := VariableOrbitPlaneRange.swap clean
    exact Or.inr ⟨hq,hp,c,h,fun f => one.mp f h,j,i,VariableOrbitPlaneRange.remaining c h j⟩
  exact Or.inl ⟨hp,hq,clean,one.mpr h,h,i,j,VariableOrbitPlaneRange.remaining clean (one.mpr h) i⟩

theorem bound (ep : 0<ε) (left : s.Coprime M) (right : r.Coprime N)
    (m : 4 ∣ M) (n : 4 ∣ N) (a : s%4=3) (b : r%4=3) :
    Tendsto (fun X => (#{x ∈ space M N s r X | ¬Chosen ε x}:ℝ) /
      (space M N s r X).card) atTop (𝓝 0) := by
  have upper := (VariableOrbitPlaneThin.bound left right).add
    (VariableOrbitPlaneMirror.bound ep left right)
  rw [add_zero] at upper
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ upper
  refine Eventually.of_forall fun X => ?_
  rw [←add_div,←Nat.cast_add]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  rintro ⟨p,q⟩ hx
  obtain ⟨mem,fail⟩ := mem_filter.mp hx
  obtain ⟨pr,_,s'⟩ := VariableOrbitPlaneBox.mem.mp (mem_product.mp mem).1
  obtain ⟨qr,_,r'⟩ := VariableOrbitPlaneBox.mem.mp (mem_product.mp mem).2
  let hp : Fact p.Prime := ⟨pr⟩
  let hq : Fact q.Prime := ⟨qr⟩
  by_cases c : Clean p q
  · refine mem_union_right _ (mem_filter.mpr ⟨mem,?_⟩)
    by_contra bad
    exact fail (choose c (Eq.trans (Nat.ModEq.of_dvd m s') a)
      (Eq.trans (Nat.ModEq.of_dvd n r') b) (Classical.byContradiction fun f => bad (Or.inl ⟨hp,hq,f⟩))
      (Classical.byContradiction fun f => bad (Or.inr ⟨hq,hp,f⟩)))
  exact mem_union_left _ (mem_filter.mpr ⟨mem,c⟩)

#print axioms choose
#print axioms bound

end
end Proofs.Beal.VariableOrbitPlaneJoint
