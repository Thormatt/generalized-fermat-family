module

public import Proofs.Beal.VariableOrbitBridgeClasses
public import Proofs.Beal.VariableOrbitBridgeDeficit
public import Proofs.Beal.VariableOrbitBridgeDiscard
import Mathlib.Tactic

/-! # Many conductors carry a long interval of selected right primes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBridgeCoverage
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset Filter
open scoped Classical
open VariableOrbitBridgeDeficit (deficit cost count)
open VariableOrbitBridgePrimes (box)
open VariableOrbitBridgeFrequencies (Band)
open VariableOrbitReverseClass (classes)

def Rich (t p : ℕ) : Prop :=
  ∃ _ : Fact p.Prime, t^100 ≤ count (box (t^104)) (classes p)

def conductors (t : ℕ) := (box (t^64)).filter (Rich t)

theorem band {t : ℕ} {S : Finset ℕ} (h : S ⊆ box (t^64)) : Band (t^64) S :=
  ⟨fun _ hp => (mem_filter.mp (h hp)).2.1,
   fun _ hp => (mem_Ioc.mp (mem_filter.mp (h hp)).1).1,
   fun _ hp => (mem_Ioc.mp (mem_filter.mp (h hp)).1).2⟩

theorem exceptional : ∀ᶠ t : ℕ in atTop,
    #{p ∈ box (t^64) | ¬ Rich t p} ≤ t^34 := by
  filter_upwards [eventually_ge_atTop 2048,VariableOrbitBridgePrimes.bound 103,
    VariableOrbitBridgeClasses.bound] with t big many supp
  refine deficit (Q:=box (t^104)) big (band (filter_subset _ _)) ?_
    (VariableOrbitBridgeDiscard.box_le _) ?_
  · intro q hq
    have hi := (mem_Ioc.mp (mem_filter.mp hq).1).2
    exact mem_range.mpr (Nat.lt_succ_of_le hi)
  intro p hp
  obtain ⟨mem,poor⟩ := mem_filter.mp hp
  obtain ⟨bounds,pr,mod⟩ := mem_filter.mp mem
  obtain ⟨lo,hi⟩ := mem_Ioc.mp bounds
  let _ : Fact p.Prime := ⟨pr⟩
  exact cost (by omega : 2≤t) many (supp p lo hi mod) (lt_of_not_ge fun h => poor ⟨⟨pr⟩,h⟩)

theorem bound : ∀ᶠ t : ℕ in atTop, 2*t^62 ≤ (conductors t).card := by
  filter_upwards [eventually_ge_atTop 3,VariableOrbitBridgePrimes.bound 63,
    exceptional] with t big many bad
  have eq := card_filter_add_card_filter_not (s:=box (t^64)) (Rich t)
  have h : 2*t^62 + t^34 ≤ t^63 := calc
    _ ≤ 2*t^62 + t^62 := Nat.add_le_add_left
      (Nat.pow_le_pow_right (by omega : 0<t) (by decide)) _
    _ = 3*t^62 := by ring
    _ ≤ t*t^62 := Nat.mul_le_mul_right _ big
    _ = t^63 := (pow_succ' _ _).symm
  unfold conductors
  change t^63 ≤ (box (t^64)).card at many
  omega

#print axioms exceptional
#print axioms bound

end
end Proofs.Beal.VariableOrbitBridgeCoverage
