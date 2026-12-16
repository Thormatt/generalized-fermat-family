module

public import Proofs.Beal.VariableOrbitMotionDescent
public import Proofs.Beal.VariableOrbitWittGal
import Mathlib.Tactic

/-! # The coefficient Frobenius index from a split cyclotomic place -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMotionWitt
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableCover VariableLocalization VariableWitt VariableAmbient
open VariableOrbitWittInclude (ext)

variable {q : ℕ} [Fact q.Prime] {M : Type*} [Field M] [Finite M] [CharP M q]
    {E L : Type*} [Field E] [Field L] [Algebra E L] {ζ : E}
    {c : PowerClasses q E}
    (τ : Gal(L/E)) (i : ZMod q →+* M)
    (f : L →+* T q M) (g : E →+* T q (ZMod q))

local notation "φ" => VariableOrbitWittInclude.ext q (frobenius M q)
local notation "ι" => VariableOrbitWittInclude.ext q i

theorem motion (sq : ∀ u, f (algebraMap E L u)=ι (g u))
    (deg : Module.finrank E L=q) (nt : τ ≠ 1) (hz : IsPrimitiveRoot ζ q)
    (kill : powerMap q (algebraMap E L) c=1) (live : c≠1) :
    ∃ h : ℕ, h<q ∧ (∀ y, φ (f y)=f ((τ^h) y)) ∧ (h=0 ↔ powerMap q g c=1) :=
  VariableOrbitMotionDescent.motion τ f φ ι g
    (VariableOrbitWittGal.fixed q i) (VariableOrbitWittGal.descend q i) sq deg nt hz kill live

theorem nontrivial (sq : ∀ u, f (algebraMap E L u)=ι (g u))
    (deg : Module.finrank E L=q) (nt : τ ≠ 1) (hz : IsPrimitiveRoot ζ q)
    (kill : powerMap q (algebraMap E L) c=1) (live : powerMap q g c≠1) :
    ∃ h : ℕ, ¬q ∣ h ∧ ∀ y, φ (f y)=f ((τ^h) y) := by
  obtain ⟨h,lt,act,iff⟩ := motion τ i f g sq deg nt hz kill (by rintro rfl; exact live (map_one _))
  exact ⟨h,fun dv => live (iff.mp (Nat.eq_zero_of_dvd_of_lt dv lt)),act⟩

theorem fixed (x : PowerClasses q (T q (ZMod q))) :
    powerMap q φ (powerMap q ι x) = powerMap q ι x := by
  obtain ⟨v,rfl⟩ := VariableOrbitInflation.onto x
  exact congrArg (VariableExclusion.powerClass q) (Units.ext (VariableOrbitWittGal.fixed q i (v:_)))

#print axioms motion
#print axioms nontrivial
#print axioms fixed

end
end Proofs.Beal.VariableOrbitMotionWitt
