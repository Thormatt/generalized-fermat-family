module

public import Proofs.Beal.VariableOrbitMotionWitt
public import Proofs.Beal.VariableOrbitSumResidue
import Mathlib.Tactic

/-! # A single-place criterion for a fixed line direction -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMotionBlock
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableCover VariableLocalization
open VariableExclusion (powerClass)
open VariableOrbitSumMotion (Data value)
open VariableOrbitLastBlock (Blocked)

variable {q : ℕ} [Fact q.Prime] {I : Type*}
    {k E : Type*} [Field k] [Field E] [Algebra k E]
    {K F : Type*} [Field K] [CharZero K] [Field F]
    {L : Type} [Field L] [NumberField L] [Algebra E L] [Algebra k L] [IsScalarTower k E L]
    {β ζ : E} {c : PowerClasses q E} {i : I → k →+* K}
    (D : Data (K:=fun _ => K) L β c i)
    (Φ : K →+* K) (ι : F →+* K) (g : I → E →+* F)
    (b : I → K) (t a : I → PowerClasses q K)

theorem blocked
    (fixed : ∀ y, Φ (ι y)=ι y) (desc : ∀ y, Φ y=y → ∃ z, ι z=y)
    (sq : ∀ j u, D.f j (algebraMap E L u)=ι (g j u))
    (hz : IsPrimitiveRoot ζ q) (live : c≠1)
    (nb : ∀ j, b j≠0) (j : I) (ht : powerMap q Φ (t j)=t j)
    (bad : (powerMap q (g j) c≠1 ∧ value D j≠1 ∧ powerMap q Φ (a j)=a j) ∨
      (powerMap q (g j) c=1 ∧ powerMap q Φ (a j)≠a j)) :
    Blocked (K:=fun _ : I => K) q β i b t a c := by
  choose h lt move zero using fun j => VariableOrbitMotionDescent.motion D.τ (D.f j) Φ ι
    (g j) fixed desc (sq j) D.degree D.nt hz D.killed live
  rcases bad with ⟨ne,vis,ha⟩ | ⟨eq,ha⟩
  · have motion : ¬q ∣ h j := fun dv => ne ((zero j).mp (Nat.eq_zero_of_dvd_of_lt dv (lt j)))
    exact VariableOrbitSumResidue.single D (fun _ => Φ) h move b t a nb j motion vis ht ha
  · exact VariableOrbitSumResidue.stationary D (fun _ => Φ) h move b t a nb j
      ((zero j).mpr eq) ht ha

#print axioms blocked

end
end Proofs.Beal.VariableOrbitMotionBlock
