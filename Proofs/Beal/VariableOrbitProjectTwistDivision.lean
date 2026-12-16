module

public import Proofs.Beal.VariableOrbitProjectTwistPoint
public import Proofs.Beal.VariableOrbitProjectDivision
import Mathlib.Tactic

/-! # Local division on the scaled split curve -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectTwistDivision
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitProjectDiskExist (abscissa equation residue)
open VariableOrbitProjectSimple (scale ramification)
open VariableOrbitProjectTerminal (start)
variable {R K k : Type*} [CommRing R] [IsDomain R] [Field K] [Field k]
    {g : ℕ} [hp : Fact (2*g+1).Prime] {ξ : R} {red : R →+* K}
    [IsAdicComplete (Ideal.span {1-ξ}) R]
    (surj : Function.Surjective red) (ker : ∀ a, red a=0 ↔ 1-ξ ∣ a)
    (hξ : IsPrimitiveRoot ξ (2*g+1)) (ι : R →+* k) (hi : Function.Injective ι)
    {β d : k} (hβ : β^2=d) (ne : β≠0) {b : k} (hb : b^(2*g+1) = -d)
    [IsDedekindDomain (VariableCover.Cover (2*g+1) d)]
local notation "π" => 1-ξ
local notation "X₀" => abscissa surj ker hξ
open VariableCover (Cover pointIdealClass powers)
open VariableOrbitProjectGeometric (on_curve simple)
open VariableOrbitProjectRelation (cl)
open VariableOrbitProjectTwistChart (chart)
local notation "J" => ClassGroup (Cover (2*g+1) d)
local notation "ch" => chart hξ ι hi hβ ne hb
open VariableOrbitProjectTwistPoint (P A)
local notation "p₀" => P surj ker hξ ι hi hβ ne hb
local notation "A₀" => A surj ker hξ ι hi hβ ne hb

theorem division : VariableOrbitProjectIterate.Division g π (scale ξ g) red A₀ := by
  intro s deep W
  obtain ⟨U,lead,pr⟩ := VariableOrbitProjectGeometric.principal surj ker hξ deep ι hi W
  refine ⟨U,lead,?_⟩
  let u := fun i => π^s * U i
  let w := fun i => π^(s+2*g) * W i
  obtain ⟨z,hz⟩ := pr (fun i => X₀ i (u i)) (fun i => X₀ i (w i))
    (fun i => ⟨residue surj ker hξ _ _,equation surj ker hξ _ _⟩)
    (fun i => ⟨residue surj ker hξ _ _,equation surj ker hξ _ _⟩)
  apply VariableOrbitProjectDivision.correction (VariableOrbitProjectTwistPoint.two surj ker hξ ι hi hβ ne hb)
  exact VariableOrbitProjectRelation.divide ch
    (fun i => on_curve hξ ι hi (equation surj ker hξ i (u i)))
    (fun i => on_curve hξ ι hi (equation surj ker hξ i (w i)))
    (fun i => simple hξ (VariableOrbitProjectCyclotomic.one ker) ι hi
      (residue surj ker hξ i (w i))) hz

theorem iterate {m : ℕ} (hg : 3≤g) (hm : 2≤m) (v : R) :
    ∃ u : Fin g → R,
      A₀ u ^ ((2*g+1)^(m-1)) = A₀ (start g π (scale ξ g) m v) ∧
      ∀ i, ∃ z : R, π^(g+1)*u i = π^(2*g)*z ∧
        red z = if i.val=0 then red (scale ξ g) * red v else 0 := by
  have one := VariableOrbitProjectCyclotomic.one ker
  let _ := VariableOrbitProjectSimple.char hξ one
  exact VariableOrbitProjectTerminal.terminal hg hm (VariableOrbitProjectSimple.scale_ne one)
    (division surj ker hξ ι hi hβ ne hb) v

#print axioms division
#print axioms iterate

end
end Proofs.Beal.VariableOrbitProjectTwistDivision
