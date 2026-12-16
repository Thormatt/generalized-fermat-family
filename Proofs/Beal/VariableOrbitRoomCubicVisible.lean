module

public import Proofs.Beal.VariableOrbitRoomCubicVisibleRow
public import Proofs.Beal.VariableOrbitUniversalReal
public import Proofs.Beal.VariableOrbitBernoulliReal
import Mathlib.Tactic

/-! # The same real row gives visible shifts at every cubic completion -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicVisible
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8200

open NumberField VariableWitt VariableAmbient
open VariableOrbitRankInfinityPoint (beta)
open VariableOrbitRoomCubicOrient (C map_C)
open VariableOrbitRankInfinitySign (map_beta)
open VariableOrbitRankInfinityVisible (Bright)
open VariableAwayAssembly (embed f f_embed)
open VariableOrbitRayTraceBranch (small)
open VariableOrbitRayOrbitSum (primitive)
open VariableFoldedMatrix
open VariableOrbitRayUnitFold (vector)
open VariableOrbitRayUnitDual (Dual)

variable {p q g : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [Finite K] [CharP K q] {w : K}
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] {v : B}
    (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (hw : IsPrimitiveRoot w p)
    {β : E} (model : β = embed E h hv (beta g (C v)))
include model

theorem image : f E h hw β = beta g (C (Z q (w^q))) := by
  rw [model,map_beta,map_C,map_beta,map_C,f_embed,Z,Z,liftRoot_pow,map_pow]

variable (hg : 2*g+1=q) (big : 32<p)
    (degree : Odd (orderOf (q:ZMod p))) (size : 2*orderOf (q:ZMod p)=p-1)
include hg big degree size

theorem dual {D : DigitData p q} {L : ZMod p → ZMod q} {c : ZMod q}
    (test : Dual (vector D) L c) :
    ∀ t : (ZMod p)ˣ, Bright q (small E h hw t β) := by
  intro t
  rw [small,image E h hv _ model]
  have hz := (primitive hw t.ne_zero).pow_of_coprime q
    ((Nat.coprime_primes hq.out hp.out).mpr h.ne)
  exact VariableOrbitRoomCubicVisibleRow.bright hz hg big degree size h.ne.symm test

theorem places (cop : (p:ZMod q)≠1)
    (dvd : VariableOrbitBernoulliFinite.row p q (q-1) ∣ VariableOrbitUniversalAlgebra.P p q) :
    ∀ t : (ZMod p)ˣ, Bright q (small E h hw t β) := by
  have odd : Odd q := ⟨g,hg.symm⟩
  obtain ⟨D,L,c,test⟩ := (VariableOrbitUniversalReal.criterion h.ne.symm h.odd cop odd).mpr
    (by rw [VariableOrbitBernoulliReal.real h.ne.symm]; exact dvd)
  exact dual E h hv hw model hg big degree size test

#print axioms image
#print axioms dual
#print axioms places

end
end Proofs.Beal.VariableOrbitRoomCubicVisible
