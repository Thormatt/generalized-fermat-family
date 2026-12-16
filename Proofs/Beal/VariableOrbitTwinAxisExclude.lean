module

public import Proofs.Beal.VariableOrbitTwinAxis
public import Proofs.Beal.VariableOrbitTwinAxisRatio
public import Proofs.Beal.VariableOrbitTwinRank
public import Proofs.Beal.VariableOrbitTwinRead
public import Proofs.Beal.VariableOrbitRankPositiveGeometry
import Mathlib.Tactic

/-! # Excluding the split axis from two conflicting endpoint profiles -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinAxisExclude
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 8500

set_option synthInstance.maxHeartbeats 180000

open NumberField VariableCover VariableAmbient VariableCusp
open VariableOrbitRankAudit (count)
open VariableOrbitRayAuxArtin (Laws)
open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitRayOrbitSum (primitive)
open VariableSplitWitt (Shift)
open VariableAwayJointDisk (beta beta_neg)
open VariableOrbitRayCurve (tame_beta)
open VariableOrbitRankNegativePlaces (f)
open VariableOrbitRankShiftDepth (nonzero virtuality visible reading)
open VariableOrbitTwinAxisRatio (Test conflict)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [ho : Fact (Odd q)]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] [IsCMField B]
    {v : B} (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p)
    {w : ZMod q} (hw : IsPrimitiveRoot w p)
    {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    (laws : Laws)
    {witness : ℕ → ℕ} (base : Certificate q (-1:(ZMod p)ˣ) witness)
local notation "β₀" => beta E h hv Branch.axis

include ho hv gen laws base

theorem exclude (rank : count E h ≤ q)
    (linevis : ∀ {M : Type} [Field M] [Finite M] [CharP M q] (i : ZMod q →+* M),
      VariableOrbitLineRank.Visible E h hw i)
    (vis : ∀ u : (ZMod p)ˣ, Shift h .axis ho.out (primitive hw u.ne_zero))
    (test : Test (p:=p) w)
    {a b : ℤ} {k : ℕ} (ab : IsCoprime a b) (depth : (q:ℤ)^2 ∣ b)
    (axis : VariableOrbitProjectAxisLinear.Data p q k a b v) : False := by
  obtain ⟨j,l,⟨j0,j1,j2⟩,⟨l0,l1,l2⟩,apart,other⟩ := test
  obtain ⟨_,_,y₁,e₁⟩ := VariableOrbitProjectAxisNormalize.normalized hv axis j j0 j1 j2
  obtain ⟨_,_,y₂,e₂⟩ := VariableOrbitProjectAxisNormalize.normalized hv axis l l0 l1 l2
  obtain ⟨unit,m,r,pos,power,nr⟩ := VariableOrbitShiftDepth.extract ab depth axis.hb
  have nc : (r:ZMod q)/a≠0 := div_ne_zero ((CharP.intCast_eq_zero_iff (ZMod q) q r).not.mpr nr)
    ((CharP.intCast_eq_zero_iff (ZMod q) q a).not.mpr unit)
  obtain ⟨M,_,_,_,i,solves⟩ := VariableSplitSamples.finite_extension q (ZMod q)
  have ne := nonzero E h hv ho.out hw
  let _ : IsDedekindDomain (Cover q (β₀^2)) := cover_dedekind q (pow_ne_zero _ ne)
  let _ : ∀ t : (ZMod p)ˣ, IsDedekindDomain (Cover q ((f E h hw i t β₀)^2)) :=
    fun t => cover_dedekind q (pow_ne_zero _ ((map_ne_zero (f E h hw i t)).mpr ne))
  have hj := beta_neg E h hv .axis
  have hs := tame_beta E h hv .axis gen
  have classes := VariableOrbitClassInput.of_inverse hv h.odd ho.out base
  have virt := virtuality E h hv ne
  have good := visible E h hv ho.out hw i ne vis
  have geo := VariableOrbitRankPositiveGeometry.geometry E h hw i gen ne hj hs hv classes virt good
  obtain ⟨x,y,loc,rec₁⟩ :=
    VariableOrbitTwinAxis.roots E h hv ho.out hw i gen ne solves unit pos power e₁
  obtain ⟨x',y',loc',rec₂⟩ :=
    VariableOrbitTwinAxis.roots E h hv ho.out hw i gen ne solves unit pos power e₂
  have prop := VariableOrbitTwinRank.order E h hw (VariableOrbitTwinAxisRatio.order hw)
    i gen _ laws rank (linevis i) geo (VariableOrbitRankPositiveRead.read E h hw i ne)
    (VariableOrbitRankNegativePlaces.power E h hw i ne good)
    (VariableOrbitRankRationalRestrict.divide (q:=q))
    (VariableOrbitRankPositiveRead.zero E h hw i gen ne hj hs hv classes virt)
    (VariableOrbitRankPositiveRead.ann E h hw i ne) m loc loc'
  have two : (2:M)≠0 := by
    obtain ⟨g,hg⟩ := ho.out
    exact VariableCusp.residue_two_ne hg.symm
  rcases prop with ⟨n,e⟩ | ⟨n,e⟩
  · refine conflict nc apart n (fun u => ?_)
    exact VariableOrbitTwinRead.cancel two (reading E h hv ho.out hw i ne u)
      (VariableOrbitRankQuotient.ker _) (VariableSplitWitt.detect ho.out)
      (vis u) (VariableOrbitRankShiftDigits.first E h hv ho.out (primitive hw u.ne_zero) i)
      (rec₁ u) (rec₂ u) n (congrFun e u)
  · refine conflict nc other n (fun u => ?_)
    exact VariableOrbitTwinRead.cancel two (reading E h hv ho.out hw i ne u)
      (VariableOrbitRankQuotient.ker _) (VariableSplitWitt.detect ho.out)
      (vis u) (VariableOrbitRankShiftDigits.first E h hv ho.out (primitive hw u.ne_zero) i)
      (rec₂ u) (rec₁ u) n (congrFun e u)

#print axioms exclude

end
end Proofs.Beal.VariableOrbitTwinAxisExclude
