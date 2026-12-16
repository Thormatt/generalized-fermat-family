module

public import Proofs.Beal.VariableOrbitRankShiftInputs
public import Proofs.Beal.VariableOrbitRankPositiveEndpoint
public import Proofs.Beal.VariableOrbitClassInput
import Mathlib.Tactic

/-! # Lower bound on the mixed class group from four shifted points -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankShiftRank
noncomputable section
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 9400

open NumberField VariableCover VariableAmbient VariableCusp
open VariableOrbitRankAudit (count)
open VariableOrbitRayAuxArtin (Laws)
open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitRayOrbitSum (primitive)
open VariableSplitWitt (Shift)
open VariableAwayJointDisk (beta beta_neg)
open VariableOrbitRayCurve (tame_beta)
open VariableOrbitRankNegativePlaces (f)
open VariableOrbitRankShiftDepth (nonzero virtuality visible)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [ho : Fact (Odd q)]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] [IsCMField B]
    {v : B} (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p)
    {K : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    (hw : IsPrimitiveRoot w p) (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
    {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    (laws : Laws) (big : 32<p)
    {witness : ℕ → ℕ} (base : Certificate q (-1:(ZMod p)ˣ) witness)
    (degree : Odd (orderOf (q:ZMod p))) (size : 2*orderOf (q:ZMod p)=p-1)
local notation "β₀" => beta E h hv Branch.axis

include E ho hv hw ord gen laws big base degree size

theorem forced
    (vis : ∀ u : (ZMod p)ˣ, Shift h .axis ho.out (primitive hw u.ne_zero))
    {a b : ℤ} {k : ℕ} (ab : IsCoprime a b) (depth : (q:ℤ)^2 ∣ b)
    (axis : VariableOrbitProjectAxisLinear.Data p q k a b v) : q < count E h := by
  obtain ⟨M,_,_,_,i,solves⟩ := VariableSplitSamples.finite_extension q K
  have ne := nonzero E h hv ho.out hw
  let _ : IsDedekindDomain (Cover q (β₀^2)) := cover_dedekind q (pow_ne_zero _ ne)
  let _ : ∀ t : (ZMod p)ˣ, IsDedekindDomain (Cover q ((f E h hw i t β₀)^2)) :=
    fun t => cover_dedekind q (pow_ne_zero _ ((map_ne_zero (f E h hw i t)).mpr ne))
  have geo := VariableOrbitRankPositiveEndpoint.audit E h hv hw ord i gen laws ne
    (beta_neg E h hv .axis) (tame_beta E h hv .axis gen)
    (VariableOrbitClassInput.of_inverse hv (by omega) ho.out base)
    (virtuality E h hv ne) (visible E h hv ho.out hw i ne vis)
  have large : 2 < q := by
    have := hq.out.two_le
    obtain ⟨m,e⟩ := ho.out
    omega
  exact geo.2.2 big large base degree size
    (VariableOrbitRankShiftInputs.inputs E h hv ho.out hw i gen ne solves big vis ab depth axis)

#print axioms forced

end
end Proofs.Beal.VariableOrbitRankShiftRank
