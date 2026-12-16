module

public import Proofs.Beal.VariableOrbitRankRationalGlobal
public import Proofs.Beal.VariableOrbitRankRationalLocal
import Mathlib.Tactic

/-! # Geometry and endpoint hypotheses for the rational twist -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankRationalGeometry
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open NumberField VariableCover VariableAmbient
open VariableOrbitRankRationalRoots
open VariableOrbitRayTraceBranch (small)
open VariableOrbitRankRationalData
open VariableOrbitRankSpecialize (Geometry)
open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitRankRationalGlobal
open VariableOrbitRankRationalLocal

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [ho : Fact (Odd q)]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] [IsCMField B]
    {v : B} (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p)
    {K : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    (hw : IsPrimitiveRoot w p) (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
    {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    {β : E} {n : ℕ} [IsDedekindDomain (Cover q (β^2))]
    [∀ t : (ZMod p)ˣ, IsDedekindDomain (Cover q ((small E h hw t β)^2))]
    (ne : β≠0) (scale : 2*β=(p:E)^n)
local notation "l" => orderOf (q:ZMod p)
local notation "d" => data E h hw gen ne scale
include hv

include ord in
theorem geometry {W : ℕ → ℕ} (base : Certificate q (-1:(ZMod p)ˣ) W)
    (cop : q.Coprime l) : Geometry E h hw (RingHom.id K) gen d where
  t := rfl
  r := rfl
  fixed := fixed_source E h gen scale
  zero := zero E h hv gen ne scale base
  rotate := invariant E h ne scale
  tame := tame_action E h gen ne scale
  cross := cross E h gen scale
  inject := injective E h ne scale
  commute := commute E h hw scale
  local_inj := local_inj E h hw ord ne scale cop
  image := image E h hw scale
  line := line E h hw gen ne scale
  signed := signed E h ne scale
  divide := division E h hw gen ne scale

omit [Algebra (ZMod q) K] in
theorem global_zero {W : ℕ → ℕ} (base : Certificate q (-1:(ZMod p)ˣ) W)
    (x : source E h gen scale) : read E h hw ne scale ((d).loc x)=1 := by
  funext t
  change read E h hw ne scale (localize E h hw scale (includeSource E h gen scale x)) t=1
  rw [reading E h hw ne scale,zero E h hv gen ne scale base,map_one]

#print axioms geometry
#print axioms global_zero

end
end Proofs.Beal.VariableOrbitRankRationalGeometry
