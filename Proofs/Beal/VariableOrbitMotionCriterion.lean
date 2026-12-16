module

public import Proofs.Beal.VariableOrbitMotionModel
public import Proofs.Beal.VariableOrbitMotionBlock
import Mathlib.Tactic

/-! # Eliminate the Kummer model from the single-place test -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMotionCriterion
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableCover VariableLocalization
open VariableExclusion (powerClass)
open VariableOrbitSumMotion (Data value)
open VariableOrbitLastBlock (Blocked)
open VariableOrbitMotionSign (rad irred signRoot lift place)

variable {q : ℕ} [hq : Fact q.Prime] {I : Type*}
    {k : Type*} {E : Type} [Field k] [Field E] [NumberField E] [Algebra k E]
    {K : Type*} [Field K] [CharZero K]
    {β ζ : E} {c : PowerClasses q E} {i : I → k →+* K}
    {F : Type*} [Field F] (Φ : K →+* K) (ι : F →+* K) (g : I → E →+* F)
    (j : E →+* E) (v : Eˣ) (f : I → E →+* K)
    (b : I → K) (t a : I → PowerClasses q K)

theorem blocked
    (hz : IsPrimitiveRoot ζ q) (live : c≠1) (sign : powerMap q j c=c⁻¹)
    (fix : j.comp (algebraMap k E)=algebraMap k E) (neg : j β= -β)
    (hv : (v:E)=((2*β)⁻¹)^2)
    (base : ∀ d, (f d).comp (algebraMap k E)=i d)
    (kill : ∀ d, powerMap q (f d) c=1)
    (fixed : ∀ y, Φ (ι y)=ι y) (desc : ∀ y, Φ y=y → ∃ z, ι z=y)
    (sq : ∀ d u, f d u=ι (g d u))
    (nb : ∀ d, b d≠0) (d : I) (ht : powerMap q Φ (t d)=t d)
    (bad : (powerMap q (g d) c≠1 ∧ powerMap q (f d) (powerClass q v)≠1 ∧
      powerMap q Φ (a d)=a d) ∨
      (powerMap q (g d) c=1 ∧ powerMap q Φ (a d)≠a d)) :
    Blocked (K:=fun _ : I => K) q β i b t a c := by
  obtain ⟨L,fl,nl,ae,ak,tower,D,agree,ev⟩ :=
    VariableOrbitMotionModel.model j v f hz live sign fix neg hv base kill
  apply VariableOrbitMotionBlock.blocked D Φ ι g b t a fixed desc
    (fun r u => (agree r u).trans (sq r u)) hz live nb d ht
  rw [ev]
  exact bad

#print axioms blocked

end
end Proofs.Beal.VariableOrbitMotionCriterion
