module

public import Proofs.Beal.VariableOrbitRoomScoreProduct
public import Proofs.Beal.VariableOrbitRoomScoreWitt
public import Proofs.Beal.VariableOrbitRoomSplitProduct
public import Proofs.Beal.VariableOrbitCMRational
import Mathlib.Tactic

/-! # The integer determinant test as a sum of counts of scalar zeros -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomScoreFourth
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open scoped Classical VariableWitt
open VariableOrbitRoomSplitField (F O enough)
open VariableOrbitRoomSplitProduct (eig)
open VariableOrbitRoomScore (score)
open VariableOrbitRoomScoreProduct (threshold layer)
open VariableOrbitCMGroupDet (conv)
open VariableOrbitCMKernel (kernel)
open VariableOrbitCMDeterminant (delta)
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 240000
variable {p q N : ℕ} [hq : Fact q.Prime]

section
variable [NeZero N]

def sum (q r : ℕ) [Fact q.Prime] (t : (ZMod N)ˣ → ℤ) :=
  ∑ χ : DirichletCharacter (O q N) N, score r (q:O q N) (eig t χ)

theorem exact_sum (good : ¬q ∣ N.totient) (r : ℕ) (t : (ZMod N)ˣ → ℤ) :
    q^r ∣ (conv t).det.natAbs ↔ r ≤ sum q r t := by
  let _ := enough q N good
  have pr := VariableOrbitRoomScoreWitt.prime (q:=q) (F q N)
  rw [sum,← threshold pr,← VariableOrbitRoomSplitProduct.det,
    VariableOrbitRoomScoreWitt.congruence,← Int.natAbs_dvd_natAbs]
  simp
end

variable [hp : Fact p.Prime] (h : VariableAwayFields.Range p q)
local notation "N₀" => (p*q)
local notation "D" => DirichletCharacter (O q N₀) N₀

def cost (r : ℕ) := sum q r (kernel h)

def zeros (j : ℕ) :=
  (univ.filter fun χ : D => (q:O q N₀)^j ∣ eig (kernel h) χ).card

theorem layers (r : ℕ) : cost h r = ∑ j ∈ range r, zeros h (j+1) := by
  rw [cost,sum,layer]
  rfl

theorem criterion (cop : (p:ZMod q)≠1) (r : ℕ) :
    q^r ∣ (delta h).natAbs ↔ r ≤ cost h r := by
  have good := VariableOrbitCMRational.tame h cop
  rw [ZMod.card_units_eq_totient] at good
  rw [delta,VariableOrbitCMKernel.matrix_eq]
  exact exact_sum good r (kernel h)

theorem fourth (cop : (p:ZMod q)≠1) :
    (¬q^4 ∣ (delta h).natAbs) ↔
      zeros h 1 + zeros h 2 + zeros h 3 + zeros h 4 < 4 := by
  rw [criterion h cop,not_le,layers]
  simp only [sum_range_succ,sum_range_zero,zero_add]

#print axioms exact_sum
#print axioms criterion
#print axioms fourth

end
end Proofs.Beal.VariableOrbitRoomScoreFourth
