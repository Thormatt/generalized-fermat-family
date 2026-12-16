module

public import Proofs.Beal.VariableOrbitTwinCross
public import Proofs.Beal.VariableOrbitRankInfinityReal
import all Proofs.Beal.VariableRealFactor
import Mathlib.Tactic

/-! # Virtuality on the common curve from the two split poles -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinVirtual
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

set_option synthInstance.maxHeartbeats 180000

open NumberField VariableCover VariableLocalization
open VariableAwayAssembly (embed)
open VariableOrbitRayTame (gal)
open VariableOrbitRayCurve (tame_embed)
open VariableOrbitRankInfinityPoint (beta scale ref)
open VariableOrbitRankNegativeDivision (Virtuality)
open VariableOrbitTwinPoles (C)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

/-- Cancellation of the common prime-conductor valuation also works above p. -/
theorem units {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (V : Valuation K Γ) {z : K} (hz : IsPrimitiveRoot z p) (big : 7 ≤ p) :
    V (C z) = 1 ∧ V (1-C z) = 1 := by
  have nz := V.ne_zero_iff.mpr (sub_ne_zero.mpr (hz.ne_one hp.out.one_lt).symm)
  have val (n : ℕ) (pos : 0<n) (lt : n<p) : V (1-z^n) = V (1-z) :=
    VariableOrbitRankInfinitySupport.same V hz (by rw [pow_right_comm,hz.pow_eq_one,one_pow])
      (hz.pow_ne_one_of_pos_of_lt pos.ne' lt)
  obtain ⟨a,b,_⟩ := VariableOrbitTwinCross.factors hz big
  have h₂ := val 2 (by decide) (by omega)
  have h₃ := val 3 (by decide) (by omega)
  have h₄ := val 4 (by decide) (by omega)
  constructor
  · rw [a,map_div₀,map_mul,V.map_neg,VariableOrbitUnitLocal.root V hz,h₂,h₄,one_mul,div_self nz]
  rw [b,map_div₀,map_mul,map_mul,h₂,h₃,h₄,div_self (mul_ne_zero nz nz)]

variable (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
    {v : B} (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p)
    {g : ℕ} {β : E} (model : β = embed E h hv (beta g (C v)))
local notation "ι" => embed E h hv

include model in
theorem nonzero (big : 7 ≤ p) : β ≠ 0 := by
  rw [model]
  exact (map_ne_zero ι).mpr (VariableOrbitRankInfinityPoint.nz two_ne_zero
    (VariableOrbitTwinCross.ne hv big) (VariableOrbitTwinCross.complement hv big)
    (VariableOrbitTwinCross.unit hv big) g).2.1

include model in
theorem tame_fixed {d : ℕ} (gen : IsPrimitiveRoot (d:ZMod q) (q-1)) :
    gal h E gen β = β := by
  rw [model,tame_embed E h hv gen]

section Real
variable [IsCMField B]
local notation "c" => IsCMField.complexConj B

omit [IsCyclotomicExtension {p} ℚ B] in
include hv in
theorem fixed (big : 7 ≤ p) (g : ℕ) :
    c (scale (C v)) = scale (C v) ∧
    c (beta g (C v)) = beta g (C v) ∧
    c (ref g (C v)) = ref g (C v) := by
  have e : c (C v) = C v := by
    rw [show c (C v) = C (c v) by simp [C],VariableRealFactor.conj_root hv,
      VariableOrbitTwinCross.C_inv hv big]
  simp only [VariableOrbitRankInfinitySign.map_scale,VariableOrbitRankInfinitySign.map_beta,
    VariableOrbitRankInfinitySign.map_ref,e,and_self]

include model in
theorem j_fixed (big : 7 ≤ p) : VariableAwayFields.j E h β=β := by
  rw [model,VariableAwayFields.restrict E h ι,(fixed hv big g).2.1]

end Real

variable [Fact (Odd q)] [IsDedekindDomain (Cover q (β^2))]

include model in
theorem virtuality (hg : 2*g+1=q) (big : 7 ≤ p) (ne : β ≠ 0) : Virtuality E h ne := by
  intro a sign
  apply VariableOrbitProjectSupport.virtuality E h rfl ne _ a sign
  intro P _
  let V := (P.valuation E).comap ι
  obtain ⟨s,t⟩ := units V hv big
  refine ⟨V (2*C v-1),?_⟩
  rw [model,←map_ofNat ι 2,←map_mul]
  exact VariableOrbitRankInfinityVirtual.order hg two_ne_zero
    (VariableOrbitTwinCross.unit hv big) V s t

#print axioms units
#print axioms nonzero
#print axioms tame_fixed
#print axioms fixed
#print axioms j_fixed
#print axioms virtuality

end
end Proofs.Beal.VariableOrbitTwinVirtual
