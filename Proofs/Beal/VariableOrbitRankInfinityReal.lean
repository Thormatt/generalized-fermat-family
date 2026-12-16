module

public import Proofs.Beal.VariableOrbitRankInfinityGlobal
public import Proofs.Beal.VariableOrbitRankInfinitySign
public import Proofs.Beal.VariableOrbitRankInfinityVirtual
public import Proofs.Beal.VariableOrbitRankNegativeDivision
import all Proofs.Beal.VariableRealFactor
import Mathlib.Tactic

/-! # Reality and virtuality of the infinity parameter -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinityReal
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open NumberField VariableCover VariableLocalization
open VariableAwayAssembly (embed)
open VariableOrbitRayTame (gal)
open VariableOrbitRayCurve (tame_embed)
open VariableOrbitRankNegativeGroup (theta tame)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
    {v : B} (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p)
local notation "ι" => embed E h hv
local notation "θ" => RingEquiv.toRingHom (VariableAwayFields.j E h)

open VariableOrbitRankInfinityPoint (beta scale ref)
open VariableOrbitRankInfinityDistinct (C J L labels)
open VariableOrbitRankNegativeDivision (Virtuality)

variable {g : ℕ} {o : Bool} {β : E}
    (model : β = embed E h hv (beta g (C o v)))

include model in
theorem nonzero (big : 32 < p) (ns : 2*C o v-1≠0) : β ≠ 0 := by
  have a := labels hv big o
  have good : C o v≠0 ∧ 1-C o v≠0 :=
    VariableOrbitRankInfinityFour.good rfl a.ja a.ka a.la a.jk a.jl a.lk
  rw [model]
  exact (map_ne_zero ι).mpr (VariableOrbitRankInfinityPoint.nz two_ne_zero good.1 good.2 ns g).2.1

include model in
theorem tame_fixed {d : ℕ} (gen : IsPrimitiveRoot (d:ZMod q) (q-1)) :
    gal h E gen β = β := by
  rw [model,tame_embed E h hv gen]

section Real
variable [IsCMField B]
local notation "c" => IsCMField.complexConj B

omit [IsCyclotomicExtension {p} ℚ B] in
include hv in
theorem fixed (o : Bool) (g : ℕ) :
    c (scale (C o v)) = scale (C o v) ∧
    c (beta g (C o v)) = beta g (C o v) ∧
    c (ref g (C o v)) = ref g (C o v) :=
  VariableOrbitRankInfinitySign.fixed (σ:=c) (VariableRealFactor.conj_root hv) o g

include model in
theorem j_fixed : VariableAwayFields.j E h β=β := by
  rw [model,VariableAwayFields.restrict E h ι,(fixed hv o g).2.1]

end Real

variable [Fact (Odd q)] [IsDedekindDomain (Cover q (β^2))]

include model in
theorem virtuality (hg : 2*g+1=q) (big : 32<p)
    (ns : 2*C o v-1≠0) (ne : β ≠ 0) : Virtuality E h ne := by
  have a := labels hv big o
  exact VariableOrbitRankInfinityVirtual.virtuality E h hg ι rfl ns hv a.xx.pow_eq_one
    a.jj.pow_eq_one a.kk.pow_eq_one a.ll.pow_eq_one a.ja a.ka a.la a.jk a.jl a.lk rfl ne model

#print axioms nonzero
#print axioms tame_fixed
#print axioms fixed
#print axioms j_fixed
#print axioms virtuality

end
end Proofs.Beal.VariableOrbitRankInfinityReal
