module

public import Proofs.Beal.VariableOrbitProjectIntegralPoint
public import Proofs.Beal.VariableOrbitProjectTwistTower
public import Proofs.Beal.VariableOrbitProjectWittFrob
import Mathlib.Tactic

/-! # A projected division over the canonical local field at every odd prime at least seven -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectWittTower
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableAmbient VariableWitt VariableIntegral VariableOrbitProjectOrder
  VariableOrbitProjectComplete VariableOrbitProjectResidue
variable {q : ℕ} [hq : Fact q.Prime]
    {K : Type*} [Field K] [Finite K] [CharP K q] [ho : Fact (Odd q)]
local notation "O" => order q K
local notation "L" => T q K
local notation "ι" => algebraMap O L
local notation "r₀" => red q K
open VariableCover (Cover pointIdealClass)
open VariableLocalization (classMap)
open VariableSplitThirdChain (D)
local notation "Φ" => VariableOrbitWittInclude.ext q (frobenius K q)
variable {d β : T q K} [IsDedekindDomain (Cover q d)] (hβ : β^2=d) (ne : β≠0)
    (hd : VariableOrbitWittInclude.ext q (frobenius K q) d=d)
    (fix : VariableOrbitWittInclude.ext q (frobenius K q) β=β)
local notation "J₁" => ClassGroup (Cover q d)
local notation "χ₁" => VariableSplitSigned.signedCharacter q hβ ne

variable {m : ℕ} (large : 7≤q) (hm : 2≤m) {v y : order q K} (yv : y=(q:order q K)^m*v)
    (live : red q K v ≠ red q K v^q) {x : T q K}
    (point : x^q=(β*algebraMap (order q K) (T q K) y)^2-d)

include large hm yv live fix in
theorem tower :
    ∃ U R : J₁, U^(q^ (m-1) : ℕ) = pointIdealClass x (β*ι y) point/R ∧
      R^2=1 ∧ χ₁ (D (classMap q Φ hd) (U^2))≠1 := by
  obtain ⟨g,eq⟩ := ho.out
  subst q
  exact VariableOrbitProjectTwistTower.tower
    (surj (2*g+1) K) (ker (2*g+1) K) (primitive (2*g+1) K) hβ ne
    (VariableOrbitProjectWittFrob.fix (2*g+1) K) (VariableOrbitProjectWittFrob.residue (2*g+1) K)
    (fun z => (VariableOrbitProjectWittFrob.compat (2*g+1) K z).symm) hd fix
    (by omega) hm yv point live

#print axioms tower

end
end Proofs.Beal.VariableOrbitProjectWittTower
