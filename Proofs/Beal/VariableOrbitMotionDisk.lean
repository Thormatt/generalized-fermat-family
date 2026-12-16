module

public import Proofs.Beal.VariableOrbitMotionBranch
public import Proofs.Beal.VariableOrbitRayTest
import Mathlib.Tactic

/-! # One-place tests at the ordinary split Witt disks -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMotionDisk
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableWitt VariableAmbient VariableLocalization VariableCover VariableCusp
open VariableExclusion (powerClass)
open VariableOrbitMotionSelection (Mismatch)
variable {q : ℕ} [Fact q.Prime] {M : Type*} [Field M] [Finite M] [CharP M q]
    {E : Type} [Field E] (i : ZMod q →+* M) (v : Eˣ)
    (f : E →+* T q M) (g : E →+* T q (ZMod q)) (c : PowerClasses q E)
    (a : PowerClasses q (T q M))
local notation "φ" => VariableOrbitWittInclude.ext q (frobenius M q)
local notation "inc" => VariableOrbitWittInclude.ext q i
local notation "shifted" => powerMap q f (powerClass q v)

theorem fixed (sq : ∀ y, f y=inc (g y)) : powerMap q φ shifted=shifted := by
  apply VariableOrbitMotionBranch.fixed
  intro y
  rw [sq,VariableOrbitWittGal.fixed]

theorem early (sq : ∀ y, f y=inc (g y)) (kill : powerMap q f c=1)
    (moves : powerMap q g c≠1) (visible : shifted≠1) :
    Mismatch q v f c shifted a false :=
  ⟨T q (ZMod q),inferInstance,φ,inc,g,VariableOrbitWittGal.fixed q i,
    VariableOrbitWittGal.descend q i,sq,fixed i v f g sq,
    Or.inl ⟨moves,kill,visible,by simp⟩⟩

theorem endpoint (sq : ∀ y, f y=inc (g y)) (still : powerMap q g c=1)
    (moves : powerMap q φ a≠a) :
    Mismatch q v f c shifted a true :=
  ⟨T q (ZMod q),inferInstance,φ,inc,g,VariableOrbitWittGal.fixed q i,
    VariableOrbitWittGal.descend q i,sq,fixed i v f g sq,Or.inr ⟨still,rfl,moves⟩⟩

theorem by_digit (sq : ∀ y, f y=inc (g y)) (still : powerMap q g c=1)
    (odd : Odd q) {x : M} (read : Reads q (ρ q M) (incl q M) a x) (moves : x^q≠x) :
    Mismatch q v f c shifted a true :=
  endpoint i v f g c a sq still (fun h => moves (VariableOrbitMotionDigit.fixed odd read h))

#print axioms early
#print axioms endpoint
#print axioms by_digit

end
end Proofs.Beal.VariableOrbitMotionDisk
