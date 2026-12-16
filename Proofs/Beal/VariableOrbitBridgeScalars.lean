module

public import Proofs.Beal.VariableOrbitBridgeLine
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

/-! # Counting the two base-dependent exceptional scalar conditions

This bound is uniform in the right prime. The separate condition on the
Fermat quotient of 2 by itself is independent of the left prime.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBridgeScalars
open Finset Filter
open VariableOrbitRayShiftScalar (fermat)
open VariableOrbitBridgeFermat (OnLine)

theorem sharp {t q : ℕ} [Fact q.Prime] (large : 4*256^16 ≤ t)
    (lo : t^104 < q) (hi : q ≤ 2*t^104) :
    #{p ∈ Ioc (t^64) (2*t^64) | p.Prime ∧
      ((fermat p q : ZMod q) = 0 ∨ ((p:ZMod q)-1)*fermat 2 q + (p:ZMod q)*fermat p q = 0)}
      ≤ 2*t^54 := by
  let I := Ioc (t^64) (2*t^64)
  let A := I.filter fun p : ℕ => p.Prime ∧ (fermat p q : ZMod q) = 0
  let B := I.filter fun p : ℕ =>
    p.Prime ∧ ((p:ZMod q)-1)*fermat 2 q + (p:ZMod q)*fermat p q = 0
  have first : A.card ≤ t^54 := by
    refine VariableOrbitBridgeLine.bound (c:=0) large lo hi
      (fun _ h => (mem_filter.mp h).2.1)
      (fun _ h => (mem_Ioc.mp (mem_filter.mp h).1).2) ?_
    intro p h
    rw [OnLine, (mem_filter.mp h).2.2, mul_zero, mul_zero, zero_add]
  have second : B.card ≤ t^54 :=
    VariableOrbitBridgeLine.bound (c:=(fermat 2 q:ZMod q)) large lo hi
      (fun _ h => (mem_filter.mp h).2.1)
      (fun _ h => (mem_Ioc.mp (mem_filter.mp h).1).2)
      (fun _ h => (mem_filter.mp h).2.2)
  rw [two_mul (t^54)]
  refine (card_le_card (t := A ∪ B) ?_).trans
    ((card_union_le _ _).trans (Nat.add_le_add first second))
  intro p h
  obtain ⟨i,pr,e|e⟩ := mem_filter.mp h
  · exact mem_union_left _ (mem_filter.mpr ⟨i,pr,e⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨i,pr,e⟩)

theorem bound : ∀ᶠ t : ℕ in atTop, ∀ (q : ℕ) [Fact q.Prime], t^104 < q → q ≤ 2*t^104 →
    #{p ∈ Ioc (t^64) (2*t^64) | p.Prime ∧
      ((fermat p q : ZMod q) = 0 ∨ ((p:ZMod q)-1)*fermat 2 q + (p:ZMod q)*fermat p q = 0)}
      ≤ t^58 := by
  filter_upwards [eventually_ge_atTop (4*256^16 : ℕ)] with t ht
  intro q hq lo hi
  calc
    _ ≤ 2*t^54 := sharp ht lo hi
    _ ≤ t^4*t^54 := Nat.mul_le_mul_right _
      ((show 2 ≤ t from le_trans (by decide) ht).trans (Nat.le_self_pow (by decide) _))
    _ = t^58 := by rw [←pow_add]

#print axioms sharp
#print axioms bound
end Proofs.Beal.VariableOrbitBridgeScalars
