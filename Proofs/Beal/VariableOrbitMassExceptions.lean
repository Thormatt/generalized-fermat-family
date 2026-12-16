module

public import Proofs.Beal.VariableOrbitMassMany
public import Proofs.Beal.VariableOrbitMassCollisions
public import Proofs.Beal.VariableOrbitMassScale
import Mathlib.Tactic

/-! # The exceptional set for the exponent of the unit group -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMassExceptions
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open scoped Classical
set_option maxHeartbeats 3000000

theorem bound {X a t : ℕ} (pos : 0<X) (large : 2^(a^4) ≤ t) (low : 4≤a) :
    (#{n ∈ Icc 1 X | t * Monoid.exponent (ZMod n)ˣ < n} : ℝ)
      ≤ 3*(X:ℝ)*(1+Real.log X)^2/2^a := by
  let A := {n ∈ Icc 1 X | a < n.primeFactors.card}
  let B := {n ∈ Icc 1 X | ∃ m : ℕ, m^2 ∣ n ∧ 2^a < m}
  let C := {n ∈ Icc 1 X | ∃ r ∈ n.primeFactors, ∃ s ∈ n.primeFactors, r≠s ∧
    2^a < Nat.gcd (r-1) (s-1)}
  let D := {n ∈ Icc 1 X | t * Monoid.exponent (ZMod n)ˣ < n}
  have sub : D ⊆ A ∪ B ∪ C := by
    intro n hn
    obtain ⟨mem,bad⟩ := mem_filter.mp hn
    let _ : NeZero n := ⟨(show 0<n from (mem_Icc.mp mem).1).ne'⟩
    by_cases h : a < n.primeFactors.card
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem,h⟩))
    by_cases sq : ∀ m : ℕ, m^2 ∣ n → m ≤ 2^a
    · by_contra miss
      apply bad.not_ge
      refine VariableOrbitMassScale.bound (le_of_not_gt h) sq ?_ large low
      intro r hr s hs rs
      exact le_of_not_gt fun gt => miss (mem_union_right _
        (mem_filter.mpr ⟨mem,r,hr,s,hs,rs,gt⟩))
    push Not at sq
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem,sq⟩))
  have h : D.card ≤ A.card+B.card+C.card :=
    (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  have log := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast pos)
  let v := (X:ℝ)*(1+Real.log X)^2 / 2^a
  have ha : (A.card:ℝ) ≤ v := by
    refine (VariableOrbitMassMany.bound pos a).trans ?_
    unfold v
    gcongr
    nlinarith
  have hb : (B.card:ℝ) ≤ v := by
    have b := VariableOrbitMassSquares.bound pos (show 0 < 2^a by positivity)
    rw [Nat.cast_pow,Nat.cast_ofNat] at b
    refine b.trans ?_
    unfold v
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) (by nlinarith))
      (by positivity)
  have hc : (C.card:ℝ) ≤ v := by
    have c := VariableOrbitMassCollisions.bound pos (show 0 < 2^a by positivity)
    rw [Nat.cast_pow,Nat.cast_ofNat] at c
    exact c
  calc
    _ ≤ (A.card:ℝ)+B.card+C.card := by exact_mod_cast h
    _ ≤ v+v+v := add_le_add (add_le_add ha hb) hc
    _ = _ := by unfold v; ring

#print axioms bound

end
end Proofs.Beal.VariableOrbitMassExceptions
