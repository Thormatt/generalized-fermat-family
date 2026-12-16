module

public import Proofs.Beal.VariableOrbitTwinInfinity
public import Proofs.Beal.VariableOrbitTwinTests
public import Proofs.Beal.VariableOrbitTwinVirtual
public import Proofs.Beal.VariableOrbitTwinBright
import Mathlib.Tactic

/-! # A general split-prime exclusion from a single visible class -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinExclude
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableCover VariableAmbient VariableCusp
open VariableOrbitTwinPoles (C)
open VariableOrbitRankInfinityPoint (beta)
open VariableOrbitRankNegativePlaces (f)
open VariableOrbitTwinVirtual (j_fixed tame_fixed nonzero virtuality)
open VariableOrbitRankInfinityPower (Data)
set_option maxHeartbeats 6800000
set_option maxRecDepth 9200
set_option synthInstance.maxHeartbeats 260000
open NumberField VariableCover VariableRealFactor
open VariableOrbitJacobiLinear (Certificate)
open VariableScalarLift (EqualException)
open VariableOrbitRankAudit (count)
open VariableOrbitRayAuxArtin (Laws)
open VariableOrbitRayOrbitSum (primitive)
open VariableSplitWitt (Shift)
open VariableMultiples (Excluded)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [ho : Fact (Odd q)]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] [IsCMField B]
    {v : B} (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p)
    {w : ZMod q} (hw : IsPrimitiveRoot w p)
    {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    (laws : Laws) (big : 7≤p)
    {witness : ℕ → ℕ} (base : Certificate q (-1:(ZMod p)ˣ) witness)
    (slope : VariableAwaySlope.Sound p q)
    (rank : count E h ≤ q)
    (linevis : ∀ {M : Type} [Field M] [Finite M] [CharP M q] (i : ZMod q →+* M),
      VariableOrbitLineRank.Visible E h hw i)
    (vis : ∀ u : (ZMod p)ˣ, Shift h .axis ho.out (primitive hw u.ne_zero))
    (equal : ¬ EqualException p q 0) (ramified : ¬ EqualException p q 1)


include hv gen laws big base rank linevis ho

theorem exclude (test : VariableOrbitTwinBright.Test p w)
    {a b : ℤ} (ab : IsCoprime a b) (depth : (q:ℤ)^2 ∣ a+b)
    (sn : a+b≠0) (input : Data p q a b v) : False := by
  obtain ⟨r,hr⟩ := ho.out
  obtain ⟨M,_,_,_,i,solves⟩ := VariableSplitSamples.finite_extension q (ZMod q)
  let β := VariableAwayAssembly.embed E h hv (beta r (C v))
  have model : β=VariableAwayAssembly.embed E h hv (beta r (C v)) := rfl
  have nb := nonzero E h hv model big
  let _ : IsDedekindDomain (Cover q (β^2)) := cover_dedekind q (pow_ne_zero _ nb)
  let _ : ∀ t : (ZMod p)ˣ, IsDedekindDomain (Cover q ((f E h hw i t β)^2)) :=
    fun t => cover_dedekind q (pow_ne_zero _ ((map_ne_zero (f E h hw i t)).mpr nb))
  have hj := j_fixed E h hv model big
  have hs := tame_fixed E h hv model gen
  have bright := VariableOrbitTwinBright.places E h hv hw model hr.symm big test
  exact VariableOrbitTwinInfinity.impossible E h hv hw i gen nb hj hs laws base rank
    (linevis i) model big hr.symm solves bright (virtuality E h hv model hr.symm big nb)
    ab depth sn input

include slope vis equal ramified in
theorem signed
    (dvd : VariableOrbitBernoulliFinite.row p q (q-1) ∣ VariableOrbitUniversalAlgebra.P p q)
    (test : VariableOrbitTwinBright.Test p w) : Excluded p q := by
  intro a b c nz prim
  exact VariableOrbitTwinTests.row E h hv hw gen laws big base slope rank linevis vis
    equal ramified dvd (exclude E h hv hw gen laws big base rank linevis test) nz prim

#print axioms exclude
#print axioms signed

end
end Proofs.Beal.VariableOrbitTwinExclude
