module

public import Proofs.Beal.VariableOrbitShiftClassSupport
public import Proofs.Beal.VariableOrbitBridgeCoverage
import Mathlib.Tactic

/-! # A uniform supply of conductors above any t^101 right primes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftSubset
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Filter Finset
open scoped Classical
open VariableOrbitBridgeCoverage (band)
open VariableOrbitBridgeDeficit (count deviation)
open VariableOrbitBridgeVariance (V)
open VariableOrbitBridgePrimes (box allBox)
open VariableOrbitReverseClass (classes)

def Rich (t : ℕ) (Q : Finset ℕ) (p : ℕ) : Prop :=
  ∃ _ : Fact p.Prime, t^100 ≤ count Q (classes p)

def conductors (t : ℕ) (Q : Finset ℕ) := (box (t^64)).filter (Rich t Q)

private theorem cost {p t : ℕ} [Fact p.Prime] {Q : Finset ℕ} {A : Finset (ZMod p)}
    (size : Q.card = t^101) (supp : 2*p ≤ t*A.card)
    (few : count Q A < t^100) : (t:ℝ)^200 ≤ V Q p := by
  have h : 2*t^100*p ≤ A.card*Q.card := calc
    _ = t^100*(2*p) := by ring
    _ ≤ t^100*(t*A.card) := Nat.mul_le_mul_left _ supp
    _ = _ := by rw [size]; ring
  have pos : (0:ℝ)<p := by exact_mod_cast (NeZero.pos p)
  have gap : 2*(t:ℝ)^100 ≤ A.card*((Q.card:ℝ)/p) := by
    rw [← mul_div_assoc,le_div_iff₀ pos]
    exact_mod_cast h
  have small : (count Q A:ℝ)<(t:ℝ)^100 := by exact_mod_cast few
  refine le_trans ?_ (deviation Q A)
  rw [← neg_sq ((count Q A:ℝ) - A.card*((Q.card:ℝ)/p)),show (t:ℝ)^200=((t:ℝ)^100)^2 by ring]
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem exceptional : ∀ᶠ t : ℕ in atTop, ∀ Q : Finset ℕ, Q ⊆ allBox (t^104) →
    Q.card = t^101 → #{p ∈ box (t^64) | ¬ Rich t Q p} ≤ t^34 := by
  filter_upwards [eventually_ge_atTop 2048,VariableOrbitShiftClassSupport.bound] with t big supp
  intro Q sub size
  let S := {p ∈ box (t^64) | ¬ Rich t Q p}
  have sparse (p : ℕ) (hp : p ∈ S) : (t:ℝ)^200 ≤ V Q p := by
    obtain ⟨mem,poor⟩ := mem_filter.mp hp
    obtain ⟨bounds,pr,mod⟩ := mem_filter.mp mem
    obtain ⟨lo,hi⟩ := mem_Ioc.mp bounds
    let _ : Fact p.Prime := ⟨pr⟩
    exact cost size (supp p lo hi mod) (lt_of_not_ge fun h => poor ⟨⟨pr⟩,h⟩)
  have sum : (S.card:ℝ)*(t:ℝ)^200 ≤ (t:ℝ)^234 := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum sparse).trans (VariableOrbitBridgeTotal.bound big
      (band (filter_subset _ _)) ?_ ((card_le_card sub).trans (VariableOrbitBridgePrimes.all_le _)))
    intro q hq
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp (mem_filter.mp (sub hq)).1).2)
  rw [show (t:ℝ)^234=(t:ℝ)^34*t^200 by ring] at sum
  have pos : (0:ℝ)<t := by positivity
  exact_mod_cast le_of_mul_le_mul_right sum (by positivity)

theorem bound : ∀ᶠ t : ℕ in atTop, ∀ Q : Finset ℕ, Q ⊆ allBox (t^104) →
    Q.card = t^101 → 2*t^62 ≤ (conductors t Q).card := by
  filter_upwards [eventually_ge_atTop 3,VariableOrbitBridgePrimes.bound 63,
    exceptional] with t big many exc
  intro Q sub size
  have bad := exc Q sub size
  have split := card_filter_add_card_filter_not (s:=box (t^64)) (Rich t Q)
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
end Proofs.Beal.VariableOrbitShiftSubset
