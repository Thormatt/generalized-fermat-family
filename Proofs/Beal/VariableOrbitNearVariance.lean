module

public import Proofs.Beal.VariableOrbitNearSupport
public import Proofs.Beal.VariableOrbitShiftSubset
import Mathlib.Tactic

/-! # Uniform class counts in a variable range of right prime sets -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitNearVariance
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Filter Finset
open scoped Classical
open VariableOrbitBridgePrimes (box allBox)
open VariableOrbitNearRoot (u)
open VariableOrbitBridgeDeficit (count deviation)
open VariableOrbitReverseClass (classes)
set_option maxHeartbeats 2200000
open VariableOrbitBridgeVariance (V)
open VariableOrbitBridgeCoverage (band)

def Rich (K t : ℕ) (Q : Finset ℕ) (p : ℕ) : Prop :=
  ∃ _ : Fact p.Prime, t^104 ≤ (u K t)^2 * count Q (classes p)

theorem cost {p t v : ℕ} [Fact p.Prime] {Q : Finset ℕ} {A : Finset (ZMod p)}
    (vp : 0<v) (vl : v≤t) (size : t^104 ≤ v * Q.card) (supp : 2*p ≤ v*A.card)
    (few : v^2*count Q A < t^104) : (t:ℝ)^200 ≤ V Q p := by
  have small : v^2*t^100 ≤ t^104 := calc
    _ ≤ t^2*t^100 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left vl _)
    _ = t^102 := by rw [←pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have cap : (count Q A + t^100)*p ≤ A.card*Q.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<v^2 by positivity)
    calc
      _ = (v^2*count Q A + v^2*t^100)*p := by ring
      _ ≤ (t^104 + t^104)*p := Nat.mul_le_mul_right _ (Nat.add_le_add few.le small)
      _ = t^104*(2*p) := by ring
      _ ≤ (v*Q.card)*(v*A.card) := Nat.mul_le_mul size supp
      _ = _ := by ring
  have pos : (0:ℝ)<p := by exact_mod_cast (NeZero.pos p)
  have gap : (count Q A:ℝ)+(t:ℝ)^100 ≤ A.card*((Q.card:ℝ)/p) := by
    rw [←mul_div_assoc,le_div_iff₀ pos]
    exact_mod_cast cap
  apply le_trans _ (deviation Q A)
  rw [←neg_sq ((count Q A:ℝ) - A.card*((Q.card:ℝ)/p)),show (t:ℝ)^200=((t:ℝ)^100)^2 by ring]
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem exceptional (K : ℕ) (pos : 0<K) : ∀ᶠ t : ℕ in atTop,
    ∀ Q : Finset ℕ, Q ⊆ allBox (t^104) → t^104 ≤ u K t*Q.card →
    #{p ∈ box (t^64) | ¬Rich K t Q p} ≤ t^34 := by
  filter_upwards [eventually_ge_atTop 2048,VariableOrbitNearSupport.bound K pos,
    (VariableOrbitNearRoot.large K pos).eventually (eventually_gt_atTop 0)] with t big supp up
  intro Q sub size
  have le := (Nat.le_self_pow pos.ne' _).trans (VariableOrbitNearRoot.lower K pos t)
  apply VariableOrbitBridgeDeficit.deficit big (band (filter_subset _ _)) _
    ((card_le_card sub).trans (VariableOrbitBridgePrimes.all_le _))
  · intro p hp
    obtain ⟨mem,poor⟩ := mem_filter.mp hp
    obtain ⟨bounds,pr,mod⟩ := mem_filter.mp mem
    obtain ⟨lo,hi⟩ := mem_Ioc.mp bounds
    let _ : Fact p.Prime := ⟨pr⟩
    exact cost up le size (supp p lo hi mod) (lt_of_not_ge fun h => poor ⟨⟨pr⟩,h⟩)
  intro q hq
  exact mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp (mem_filter.mp (sub hq)).1).2)

#print axioms cost
#print axioms exceptional

end
end Proofs.Beal.VariableOrbitNearVariance
