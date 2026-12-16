module

public import Proofs.Beal.VariableOrbitRankNegativeGeometry
public import Proofs.Beal.VariableOrbitRoomCapacity
public import Proofs.Beal.VariableOrbitRoomCubicRank
public import Proofs.Beal.VariableOrbitRoomCubicDegree
import Mathlib.Tactic

/-! # Exclusion of the eight cubic readings in the negative subgroup -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicNegative
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open NumberField VariableCover VariableAmbient VariableWitt
open VariableOrbitRayTame (gal)
open VariableOrbitRankNegativePlaces
open VariableOrbitRankNegativeDivision (Virtuality)
open VariableOrbitRankNegativeData (data)
open VariableOrbitRankNegativeGeometry (geometry)
open VariableOrbitRankNegativeRead (read)
open VariableOrbitRoomCubicLabels (cubic L)
open VariableOrbitRoomCubicDegree (square)
open VariableOrbitRoomCapacity (Limit endpoint obstruction)

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact (Odd q)]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] [IsCMField B] {v:B}
    {K M : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    [Field M] [Finite M] [CharP M q]
    (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (hw : IsPrimitiveRoot w p)
    (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K) (i : K →+* M)
    {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1)) (limit : Limit E h)
    {β : E} [IsDedekindDomain (Cover q (β^2))] (ne : β≠0)
    (hj : VariableAwayFields.j E h β = β) (hs : gal h E gen β = β)
    [∀ t : (ZMod p)ˣ, IsDedekindDomain (Cover q ((f E h hw i t β)^2))]
    (base : VariableQuotient.NoInvertedClasses q B)
    (virt : Virtuality E h ne) (visible : Visible E h hw i ne)
local notation "d" => data E h hw i gen ne hj hs
local notation "ψ" => read E h hw i ne

include hv ord limit base virt visible

theorem exclude {m : ℕ} {c : K} (big : 32<p) (large : 7≤q)
    (degree : Odd (orderOf (q:ZMod p))) (size : 2*orderOf (q:ZMod p)=p-1)
    (nc : c≠0)
    (family : VariableOrbitRankMany.Family (q:=q) (d).loc ψ m
      (fun r : Fin 8 => c * cubic (L (w^2)) r)) : False := by
  have low := endpoint E h hw ord i gen (d) limit
    (geometry E h hw i gen ne hj hs hv base virt visible) (ψ)
    (VariableOrbitRankNegativePlaces.power E h hw i ne visible)
    (VariableOrbitRankRationalRestrict.divide (q:=q))
    (VariableOrbitRankNegativeRead.zero E h hw i gen ne hj hs hv base virt)
    (VariableOrbitRankNegativeRead.ann E h hw i ne) m
  exact obstruction low
    (VariableOrbitRoomCubicRank.scaled (square hw big) big (by omega) h.ne.symm degree size nc)
    family

#print axioms exclude

end
end Proofs.Beal.VariableOrbitRoomCubicNegative
