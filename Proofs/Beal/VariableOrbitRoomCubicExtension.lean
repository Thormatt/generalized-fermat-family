module

public import Proofs.Beal.VariableOrbitRoomCubicPoints
public import Proofs.Beal.VariableOrbitRoomCubicDisk
public import Proofs.Beal.VariableOrbitRankInfinityExtension
import Mathlib.Tactic

/-! # Cubic division and signed reading over a solvable residue extension -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicExtension
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableWitt VariableAmbient VariableSplitLocal VariableCover
open VariableOrbitRankInfinityReduction (Red UnitsLift)
open VariableOrbitRankInfinityPoint (scale beta)
open VariableOrbitWittInclude (ext integer)
variable {q : ℕ} [hq : Fact q.Prime]
    {K M : Type*} [Field K] [Finite K] [CharP K q] [Field M] [Finite M] [CharP M q]
local notation "π" => ρ q K
local notation "ι" => incl q K
local notation "π'" => ρ q M
local notation "ι'" => incl q M

set_option maxHeartbeats 2400000

open VariableOrbitRankInfinityBranch (extend)
open VariableCharacter (shift)
open VariableOrbitRankDigit (digit push)
open VariableOrbitRoomCubicConstants (profile)
open VariableOrbitRoomCubicSign (posNeg)
open VariableOrbitRoomCubicDisk (Near)
open VariableSplitSamples (Solves)
open VariableCusp (Reads)
open Finset
variable [ho : Fact (Odd q)] [Algebra (ZMod q) K] (i : K →+* M)
    {x d : W q K} (A : Disk q (ρ q K) x d)
    {g m : ℕ} {D : W q K} {z dbar : K}
    {X Y X' Y' : Fin 4 → T q M} {X₀ Y₀ β d₀ : T q M} [IsDedekindDomain (Cover q d₀)]
local notation "I" => WittVector.map i
local notation "σ" => shift q (π A.E)
local notation "R" => profile q g (π A.γ) dbar
local notation "J₀" => ClassGroup (Cover q d₀)
set_option synthInstance.maxHeartbeats 220000


theorem move (hg : 2*g+1=q) (pos : 0<g) (hm : 1 ≤ m) (solves : Solves q i)
    (hb : β^2=d₀) (ne : β≠0) (eβ : ι' (I A.β)=β)
    (hD : π D=dbar) (nd : dbar≠0) (three : (3:M)≠0)
    (ref : X₀^q=Y₀^2-d₀) (ax : X₀=ι' (I D)) (by' : Y₀=X₀^(g+1)/2)
    (curve : ∀ e, (X e)^q=(Y e)^2-d₀) (curve' : ∀ e, (X' e)^q=(Y' e)^2-d₀)
    {u : Fin 4 → W q K}
    (near : ∀ e, Near π' ι' q m (I D) Y₀ (X e) (Y e) (X' e) (Y' e) (I (u e)))
    (linear : u 0+u 1-u 2-u 3=0)
    (third : π (u 0)^3+π (u 1)^3-π (u 2)^3-π (u 3)^3=z) :
    ∃ (U : J₀) (y : M),
      posNeg (fun e => pointIdealClass _ _ (curve e) / pointIdealClass _ _ (curve' e))
        = U^(q^(3*m):ℕ) ∧
      Reads q π' ι' (VariableSplitSigned.signedCharacter q hb ne U) y ∧
      push q (i σ) y = 2 * i (digit q σ (R 0) (∑ j ∈ range g, R j) z) := by
  have e : ι' (I d)=d₀ := by rw [←hb,←eβ,←map_pow,←map_pow,←A.square]
  cases e
  cases eβ
  have hδ : π' (I D)=i dbar := congrArg i hD
  have neq : π' (I D) ≠ 0 := by rw [hδ];exact (map_ne_zero i).mpr nd
  have ex := near
  unfold Near at ex
  choose v w s s' a b zero a' b' zero' pair using ex
  refine VariableOrbitRoomCubicPoints.point (extend i A) hg pos (incl_injective q M)
    hm solves (γ:=π A.γ) (E:=π A.E) rfl rfl hδ neq three ref ax (by rw [by',ax])
    curve a b zero curve' a' b' zero' (u:=fun e => I (u e)) pair ?_ ?_
  · simpa only [map_sub,map_add,map_zero] using congrArg (⇑I) linear
  · have r := congrArg i third
    simp only [map_sub,map_add,map_pow] at r
    exact r

#print axioms move

end
end Proofs.Beal.VariableOrbitRoomCubicExtension
