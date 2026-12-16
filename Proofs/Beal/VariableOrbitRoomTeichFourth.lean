module

public import Proofs.Beal.VariableOrbitRoomTeichLine
public import Proofs.Beal.VariableOrbitCMRational
import Mathlib.Tactic

/-! # The fourth-power determinant test for a convolution of corank at most one -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomTeichFourth
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open VariableOrbitCMKernel (kernel)
open VariableOrbitCMDeterminant (delta)
open VariableOrbitCMRefine (dimension)
open VariableOrbitCMLine (zero)
open VariableOrbitRoomTeichPower (value)
open VariableOrbitRankArithmetic (Preliminary)
set_option synthInstance.maxHeartbeats 200000
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
local notation "U" => (ZMod (p*q))ˣ

theorem at_precision (h : VariableAwayFields.Range p q) (cop : (p:ZMod q) ≠ 1) (m : ℕ)
    (rank : dimension q (kernel h) + 1 = Fintype.card U)
    (χ : U →* (ZMod q)ˣ) (hz : zero (kernel h) χ) :
    q^(m+1) ∣ (delta h).natAbs ↔ value m (kernel h) χ = 0 := by
  rw [← VariableOrbitRoomTeichLine.single m _ χ rank (VariableOrbitCMRational.tame h cop) hz,
    delta, VariableOrbitCMKernel.matrix_eq, ← Int.natAbs_dvd_natAbs]
  simp

variable (a : Preliminary p q)

theorem single (rank : dimension q (kernel a.h) + 1 = Fintype.card U)
    (χ : U →* (ZMod q)ˣ) (hz : zero (kernel a.h) χ) :
    q^4 ∣ (delta a.h).natAbs ↔ value 3 (kernel a.h) χ = 0 :=
  at_precision a.h a.cop 3 rank χ hz

/-- The two possible certificates when the kernel has dimension at most one. -/
def Test : Prop :=
  dimension q (kernel a.h) = Fintype.card U ∨
    (dimension q (kernel a.h) + 1 = Fintype.card U ∧
      ∃ χ : U →* (ZMod q)ˣ, zero (kernel a.h) χ ∧ value 3 (kernel a.h) χ ≠ 0)

theorem fourth (test : Test a) : ¬q^4 ∣ (delta a.h).natAbs := by
  rcases test with full | ⟨rank,χ,hz,nz⟩
  · exact fun dv => (VariableOrbitCMRational.criterion a.h a.cop).mpr (.inl full)
      ((pow_dvd_pow q (by decide : 2 ≤ 4)).trans dv)
  exact (single a rank χ hz).not.mpr nz

theorem criterion (bound : Fintype.card U ≤ dimension q (kernel a.h) + 1) :
    ¬q^4 ∣ (delta a.h).natAbs ↔ Test a := by
  refine ⟨fun nd => ?_, fourth a⟩
  have upper : dimension q (kernel a.h) ≤ Fintype.card U := Matrix.rank_le_card_width _
  by_cases full : dimension q (kernel a.h) = Fintype.card U
  · exact Or.inl full
  have rank : dimension q (kernel a.h) + 1 = Fintype.card U := by omega
  obtain ⟨χ,hz,_⟩ := VariableOrbitCMRefine.character (kernel a.h) rank
  exact Or.inr ⟨rank,χ,hz,(single a rank χ hz).not.mp nd⟩

#print axioms at_precision
#print axioms single
#print axioms fourth
#print axioms criterion

end
end Proofs.Beal.VariableOrbitRoomTeichFourth
