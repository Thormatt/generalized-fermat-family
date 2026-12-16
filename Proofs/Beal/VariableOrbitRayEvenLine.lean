module

public import Proofs.Beal.VariableOrbitRayEvenClass
public import Proofs.Beal.VariableOrbitRayEvenUnit
public import Proofs.Beal.VariableOrbitRayTop
import Mathlib.Tactic

/-! # An even tame line forces a nontrivial ideal class of the same weight -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayEvenLine

open NumberField VariableCover VariableLocalization VariableCusp VariableClassAction
open VariableExclusion (powerClass)
open VariableSplitTameCriterion (Admissible)
open VariableAwayJointDisk (beta)
open VariableOrbitRayTame (gal)
open VariableOrbitRaySmallTests (Lines)
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact (Odd q)]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
    [IsCMField B] {v : B}
    (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (br : Branch)
    {K : Type} [Field K] [Finite K] [CharP K q] {w : K} (hw : IsPrimitiveRoot w p)
    {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    {l : ℕ} {c : PowerClasses q E}

local notation "θ" => VariableAwayFields.j E h
local notation "β₀" => beta E h hv br
local notation "σ₀" => AlgEquiv.toRingEquiv (gal h E gen)

/-- At any weight, either an actual ideal class has both symmetries
or the original power class is represented by an integral unit. -/
theorem alternative (adm : Admissible q β₀ (θ).toRingHom c)
    (eig : powerMap q (σ₀).toRingHom c = c^(g^l:ℕ)) :
    (∃ C : ClassGroup (𝓞 E), C ≠ 1 ∧ C^q = 1 ∧ action E θ C = C⁻¹ ∧
      action E σ₀ C = C^(g^l:ℕ)) ∨
    ∃ u : (𝓞 E)ˣ, c = powerClass q (VariableDetection.asUnit E u) := by
  obtain ⟨y,rfl,good⟩ := VariableOrbitRayTop.literal E h hv br adm
  exact VariableOrbitRayEvenClass.alternative σ₀ good eig

/-- No local vanishing assumption is needed for the even obstruction. -/
theorem extract (even : Even l) (adm : Admissible q β₀ (θ).toRingHom c) (nz : c ≠ 1)
    (eig : powerMap q (σ₀).toRingHom c = c^(g^l:ℕ)) :
    ∃ C : ClassGroup (𝓞 E), C ≠ 1 ∧ C^q = 1 ∧ action E θ C = C⁻¹ ∧
      action E σ₀ C = C^(g^l:ℕ) := by
  refine (alternative E h hv br gen adm eig).resolve_right ?_
  rintro ⟨u,rep⟩
  exact nz (VariableOrbitRayEvenUnit.trivial h gen even adm.2 eig u rep)

theorem of_lines {V : Eˣ} (even : Even l) (line : Lines E h hv br hw gen V l c) :
    ∃ C : ClassGroup (𝓞 E), C ≠ 1 ∧ C^q = 1 ∧ action E θ C = C⁻¹ ∧
      action E σ₀ C = C^(g^l:ℕ) := by
  obtain ⟨_,_,adm,nz,_,eig⟩ := line
  exact extract E h hv br gen even adm nz eig

#print axioms alternative
#print axioms extract
#print axioms of_lines

end
end Proofs.Beal.VariableOrbitRayEvenLine
