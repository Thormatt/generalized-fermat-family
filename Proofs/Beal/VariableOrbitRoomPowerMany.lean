module

public import Proofs.Beal.VariableOrbitRoomPowerOrbit
import Mathlib.Tactic

/-! # The size of each nonrational singular layer -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomPowerMany
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open scoped Classical
open VariableWitt
open VariableOrbitRankArithmetic (Preliminary)
open VariableOrbitRoomPowerPeriod (Avoid)
open VariableOrbitRoomRationalField (Rational)
open VariableOrbitRoomScoreOrbit (conjugate)
open VariableOrbitRoomSplitField (F O)
open VariableOrbitRoomSplitProduct (eig)
open VariableOrbitRoomScoreFourth (zeros cost layers)
open VariableOrbitCMKernel (kernel)
open VariableAwayFields (Range)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 260000

variable {p q k : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (h : Range p q)
local notation "N" => (p*q)
local notation "D" => DirichletCharacter (O q N) N
open VariableOrbitRoomPowerOrbit (iterate vanish distinct)

def far (r : ℕ) :=
  #{χ : D | (q:O q N)^r ∣ eig (kernel h) χ ∧ ¬Rational χ}

omit hp in
theorem away (χ : D) (bad : ¬Rational χ) (i : ℕ) : ¬Rational (conjugate^[i] χ) := by
  intro rat
  apply bad
  intro u
  have fixed := rat u
  rw [iterate] at fixed
  apply (iterateFrobenius (F q N) q i).injective
  change ((ρ q (F q N) (χ (u:ZMod N)))^q)^(q^i) = _
  rw [←pow_mul,mul_comm q (q^i),pow_mul]
  exact fixed

variable (a : Preliminary p q) (ok : Avoid k p q)
include a ok

theorem many {r : ℕ} (χ : D) (bad : ¬Rational χ)
    (hit : (q:O q N)^r ∣ eig (kernel h) χ) : k < far h r := by
  change k+1 ≤ _
  rw [←Fintype.card_fin (k+1),←card_univ]
  apply card_le_card_of_injOn (fun i : Fin (k+1) => conjugate^[i.val] χ)
  · intro i _
    exact mem_filter.mpr ⟨mem_univ _,(vanish _ χ i.val r).mpr hit,away χ bad _⟩
  exact (distinct a ok χ bad).injOn

theorem gap (r : ℕ) : far h r = 0 ∨ k < far h r := by
  by_cases e : far h r = 0
  · exact Or.inl e
  obtain ⟨χ,m⟩ := card_pos.mp (Nat.pos_of_ne_zero e)
  exact Or.inr (many h a ok χ (mem_filter.mp m).2.2 (mem_filter.mp m).2.1)

#print axioms away
#print axioms many
#print axioms gap

end
end Proofs.Beal.VariableOrbitRoomPowerMany
