module

public import Proofs.Beal.VariableOrbitRoomCubicPacket
public import Proofs.Beal.VariableOrbitRoomCubicDegree
public import Proofs.Beal.VariableOrbitRankInfinityReal
public import Proofs.Beal.VariableOrbitRankInfinityOffset
import all Proofs.Beal.VariableRealFactor
import Mathlib.Tactic

/-! # The common cubic twist in the negative-group model -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicModel
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open VariableOrbitRayCurve (tame_embed)
open VariableOrbitRoomCubicOrient (C map_C)
open VariableOrbitRankInfinityPoint (beta scale ref)
open VariableOrbitRankInfinitySign (map_scale map_beta map_ref)
open VariableOrbitRankNegativeDivision (Virtuality)
open VariableOrbitRankInfinityReduction (Red)
open VariableOrbitRayOrbitSum (primitive)
open VariableOrbitRankInfinityWitt (units root)
open VariableAmbient VariableWitt
open NumberField VariableCover
open VariableAwayAssembly (embed)
open VariableOrbitRayTame (gal)
set_option synthInstance.maxHeartbeats 180000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
    {v : B} (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p)

include E h hv in
theorem good {K : Type} [Field K] [Finite K] [CharP K q] {w : K}
    (hw : IsPrimitiveRoot w p) (big : 32<p) (ns : 2*C w-1≠0) :
    2*C v-1 ≠ 0 := by
  obtain ⟨t,off⟩ := VariableOrbitRankInfinityOffset.offset h hw
  have ht := primitive hw t.ne_zero
  have rv := root E h hv ht
  rw [off] at rv
  have rd := VariableOrbitRoomCubicDegree.red units hw big rv
  have nz := ((Red.two.mul rd).sub Red.one).nz units ns
  intro e
  apply nz
  have u := congrArg ((VariableAwayAssembly.f E h ht).comp (embed E h hv)) e
  rw [map_sub,map_mul,map_one,map_ofNat,map_C,map_zero] at u
  exact u

variable {g : ℕ} {β : E} (model : β=embed E h hv (beta g (C v)))

include model in
theorem nonzero (big : 32<p) (ns : 2*C v-1≠0) : β≠0 := by
  have c := VariableOrbitRoomCubicPacket.good hv big
  rw [model]
  exact (map_ne_zero _).mpr (VariableOrbitRankInfinityPoint.nz two_ne_zero c.1 c.2 ns g).2.1

include model in
theorem tame_fixed {d : ℕ} (gen : IsPrimitiveRoot (d:ZMod q) (q-1)) :
    gal h E gen β = β := by
  rw [model,tame_embed E h hv gen]

section Real
variable [IsCMField B]
local notation "c" => IsCMField.complexConj B

omit [IsCyclotomicExtension {p} ℚ B] in
include hv in
theorem fixed (big : 32<p) (g : ℕ) :
    c (scale (C v)) = scale (C v) ∧ c (beta g (C v)) = beta g (C v) ∧
      c (ref g (C v)) = ref g (C v) := by
  have ci : c (C v) = C v := by
    change (c).toRingEquiv.toRingHom (C v) = _
    rw [map_C,show (c).toRingEquiv.toRingHom v = v⁻¹ from VariableRealFactor.conj_root hv,
      VariableOrbitRoomCubicDegree.C_inv hv big]
  rw [map_scale,map_beta,map_ref,ci]
  exact ⟨rfl,rfl,rfl⟩

include model in
theorem j_fixed (big : 32<p) : VariableAwayFields.j E h β = β := by
  rw [model,VariableAwayFields.restrict E h (embed E h hv),(fixed hv big g).2.1]

end Real

variable [Fact (Odd q)] [IsDedekindDomain (Cover q (β^2))]

include model in
theorem virtuality (hg : 2*g+1=q) (big : 32<p)
    (ns : 2*C v-1≠0) (ne : β≠0) : Virtuality E h ne := by
  have a := VariableOrbitRoomCubicDistinct.labels hv big 0 0
  exact VariableOrbitRankInfinityVirtual.virtuality E h hg (embed E h hv)
    (VariableOrbitRoomCubicCross.common hv big 0 0).symm ns hv a.xx.pow_eq_one a.jj.pow_eq_one
    a.kk.pow_eq_one a.ll.pow_eq_one a.ja a.ka a.la a.jk a.jl a.lk rfl ne model

#print axioms good
#print axioms nonzero
#print axioms tame_fixed
#print axioms fixed
#print axioms j_fixed
#print axioms virtuality

end
end Proofs.Beal.VariableOrbitRoomCubicModel
