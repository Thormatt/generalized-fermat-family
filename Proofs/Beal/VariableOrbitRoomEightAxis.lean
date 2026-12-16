module

public import Proofs.Beal.VariableOrbitRoomEight
public import Proofs.Beal.VariableOrbitRoomCapacity
public import Proofs.Beal.VariableOrbitRoomAxis
import Mathlib.Tactic

/-! # The shifted axis forces at least seven dimensions -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomEightAxis
noncomputable section

set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 9400

open NumberField VariableCover VariableAmbient VariableWitt VariableCusp
open VariableSplitWitt (Shift)
open VariableOrbitRankShiftDigits (moments shift0)
open VariableOrbitRayOrbitSum (primitive)
open VariableAwayJointDisk (beta beta_neg)
open VariableOrbitRayCurve (tame_beta)
open VariableOrbitRankShiftDepth (nonzero virtuality visible)
open VariableOrbitRankQuotient (proj ModOut)
open VariableOrbitRankNegativePlaces (f branch char)
open VariableOrbitRankPositiveData (data)
open VariableOrbitRankPositiveRead (read)
open VariableOrbitRankAxis (value)
open VariableOrbitRoomCapacity (Limit)
open VariableOrbitJacobiLinear (Certificate)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [ho : Fact (Odd q)]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] [IsCMField B]
    {v : B} (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p)
    {K : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    (hw : IsPrimitiveRoot w p) (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
    {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    (limit : Limit E h) (big : 32<p)
    {witness : ℕ → ℕ} (base : Certificate q (-1:(ZMod p)ˣ) witness)
    (degree : Odd (orderOf (q:ZMod p))) (size : 2*orderOf (q:ZMod p)=p-1)

local notation "β₀" => beta E h hv Branch.axis
local notation "hj" => beta_neg E h hv Branch.axis
local notation "hs" => tame_beta E h hv Branch.axis gen
local notation "U" => (ZMod p)ˣ

include E ho hv hw ord gen limit big base degree size in
theorem exclude
    (vis : ∀ u : U, Shift h .axis ho.out (primitive hw u.ne_zero))
    {a b : ℤ} {k : ℕ} (ab : IsCoprime a b) (depth : (q:ℤ)^2 ∣ b)
    (axis : VariableOrbitProjectAxisLinear.Data p q k a b v) : False := by
  obtain ⟨M,_,_,_,i,solves⟩ := VariableSplitSamples.finite_extension q K
  have ne := nonzero E h hv ho.out hw
  let _ : IsDedekindDomain (Cover q (β₀^2)) := cover_dedekind q (pow_ne_zero _ ne)
  let _ : ∀ t : U, IsDedekindDomain (Cover q ((f E h hw i t β₀)^2)) :=
    fun t => cover_dedekind q (pow_ne_zero _ ((map_ne_zero (f E h hw i t)).mpr ne))
  have nb := VariableOrbitClassInput.of_inverse hv (by omega) ho.out base
  have virt := virtuality E h hv ne
  have light := visible E h hv ho.out hw i ne vis
  have geo := VariableOrbitRankPositiveGeometry.geometry E h hw i gen ne hj hs hv nb virt light
  obtain ⟨unit,m,r,pos,power,nr⟩ := VariableOrbitShiftDepth.extract ab depth axis.hb
  have low := VariableOrbitRoomCapacity.endpoint E h hw ord i gen
    (data E h hw i gen ne hj hs) limit geo (read E h hw i ne)
    (VariableOrbitRankNegativePlaces.power E h hw i ne light)
    (VariableOrbitRankRationalRestrict.divide (q:=q))
    (VariableOrbitRankPositiveRead.zero E h hw i gen ne hj hs hv nb virt)
    (VariableOrbitRankPositiveRead.ann E h hw i ne) m
  have c : (r:K)/a≠0 := div_ne_zero ((CharP.intCast_eq_zero_iff K q r).not.mpr nr)
    ((CharP.intCast_eq_zero_iff K q a).not.mpr unit)
  apply VariableOrbitRoomCapacity.obstruction low
    (VariableOrbitRoomEight.axis_independent hw big h.ne.symm degree size c)
  obtain ⟨u,off⟩ := VariableOrbitRankShiftDepth.offset h hw
  let B₀ := moments h ho.out (primitive hw u.ne_zero)
  let s₀ := shift0 h ho.out (primitive hw u.ne_zero)
  let χ := char E h hw i ne
  let br := branch E h hw i (β:=β₀)
  have two : (2:M)≠0 := by
    obtain ⟨g,hg⟩ := ho.out
    exact VariableCusp.residue_two_ne hg.symm
  refine ⟨W q M,T q M,M,ModOut (χ u (br u)),inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,ρ q M,incl q M,proj (χ u (br u)),i,i s₀,χ u (br u),s₀,
    B₀ 0,∑ n ∈ Finset.range (q/2),B₀ n,Pi.evalMonoidHom (fun t => ModOut (χ t (br t))) u,
    two,VariableOrbitRankShiftDepth.reading E h hv ho.out hw i ne u,
    VariableOrbitRankQuotient.ker (χ u (br u)),VariableSplitWitt.detect ho.out,vis u,
    VariableOrbitRankShiftDigits.first E h hv ho.out (primitive hw u.ne_zero) i,?_⟩
  intro j
  obtain ⟨nz,j1,j2⟩ := VariableOrbitRoomEight.valid big j
  obtain ⟨_,_,y,eq⟩ := VariableOrbitProjectAxisNormalize.normalized hv axis _ nz j1 j2
  exact VariableOrbitRankShiftInputs.roots E h hv ho.out hw i gen ne solves unit pos power eq u off

#print axioms exclude

end
end Proofs.Beal.VariableOrbitRoomEightAxis
