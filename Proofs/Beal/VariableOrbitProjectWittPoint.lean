module

public import Proofs.Beal.VariableOrbitProjectWittTower
import Mathlib.Tactic

/-! # Match an original diagonal point with the local tower at every small embedding -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectWittPoint
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableAmbient VariableWitt VariableIntegral VariableOrbitProjectOrder
  VariableOrbitProjectComplete VariableOrbitProjectResidue VariableCover
open VariableOrbitProjectIntegralPoint (normalized)
open VariableAwayFields (Range z)
open VariableOrbitRayTraceBranch (small)
open VariableSplitThirdChain (D)
open VariableLocalization (classMap)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [ho : Fact (Odd q)]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {K : Type} [Field K] [Finite K] [CharP K q] {w : K} (h : Range p q)
    (hw : IsPrimitiveRoot w p) (large : 7≤q) (deg : 1 < orderOf (q:ZMod p))
    {N S c : ℤ} {m : ℕ} (nc : ¬ (q:ℤ) ∣ c) (ns : ¬ (q:ℤ) ∣ S)
    (hm : 2≤m) (eq : N=(q:ℤ)^m*c)
    {β X : E} (ne : β≠0)
    (point : X^q = (β*normalized E (z E h) N S)^2-β^2)
    [IsDedekindDomain (Cover q (β^2))]
local notation "sm" => small E h hw
local notation "Φ" => VariableOrbitWittInclude.ext q (frobenius K q)
local notation "Y" => β*normalized E (z E h) N S
local notation "P₀" => pointIdealClass X Y point
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 110000

include large deg nc ns hm eq in
theorem lifts (t : (ZMod p)ˣ)
    [IsDedekindDomain (Cover q ((sm t β)^2))]
    (fix : Φ (sm t β)=sm t β) (hd : Φ ((sm t β)^2)=(sm t β)^2) :
    ∃ U R : ClassGroup (Cover q ((sm t β)^2)),
      U^(q^(m-1):ℕ)=classMap q (sm t) (map_pow (sm t) β 2) P₀/R ∧ R^2=1 ∧
      VariableSplitSigned.signedCharacter q (β:=sm t β) rfl ((map_ne_zero (sm t)).mpr ne)
        (D (classMap q Φ hd) (U^2))≠1 := by
  obtain ⟨v,y,yv,ey,live⟩ :=
    VariableOrbitProjectIntegralPoint.at_place E h hw (by omega) deg nc ns t eq
  have shift : sm t Y = sm t β*algebraMap (order q K) (T q K) y := by rw [map_mul,ey]
  have atL : (sm t X)^q = (sm t β*algebraMap (order q K) (T q K) y)^2-(sm t β)^2 := by
    rw [←shift,←map_pow,point,map_sub,map_pow,map_pow]
  rw [VariableLocalization.point_class_map q (sm t) (map_pow (sm t) β 2)
    X Y point _ _ atL rfl shift]
  exact VariableOrbitProjectWittTower.tower rfl ((map_ne_zero (sm t)).mpr ne)
    hd fix large hm yv live atL

#print axioms lifts

end
end Proofs.Beal.VariableOrbitProjectWittPoint
