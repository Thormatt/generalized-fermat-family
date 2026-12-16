module

public import Proofs.Beal.VariableOrbitRayGlobal
public import Proofs.Beal.VariableOrbitRayLocal
import Mathlib.Tactic

/-! # Recover full divisibility from signed admissibility on the actual branches -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRaySigned
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableWitt VariableAmbient VariableDescent VariableLocalization
open VariableRealFactor VariableSubstitution VariableCusp VariableCover VariableCharacter
open VariableAwayAssembly (f real real_compat embed f_embed integers)
open VariableAwayJointDisk (curve beta beta_square scalar)
open VariableSplitWitt (disk TestAt origin)
open VariableSplitWittDisk
set_option maxHeartbeats 2800000
set_option maxRecDepth 7500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
variable {w : ZMod q}
variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
  [IsCMField B] {v : B}
variable (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (br : Branch)
    (odd : Odd q) (hw : IsPrimitiveRoot w p)


open VariableAwayFields (product_primitive z xi z_primitive xi_primitive)
open VariableAwayAssembly (f_z f_xi)
open VariableExclusion (powerClass)
open IsDedekindDomain
open VariableSplitTameCriterion (Admissible)
local notation "θ" => VariableAwayFields.j E h
local notation "β₀" => beta E h hv br

theorem involutive : Function.Involutive θ := by
  intro x
  change (VariableAwayFields.sigma E h * VariableAwayFields.sigma E h) x=x
  rw [←sq,←VariableAwayFields.order_sigma E h,pow_orderOf_eq_one,AlgEquiv.one_apply]

variable [Fact (Odd q)]
theorem signed {c : PowerClasses q E} (adm : Admissible q β₀ (θ).toRingHom c) :
    ∃ y : Eˣ, powerClass q y=c ∧ ∀ Y : HeightOneSpectrum (𝓞 E),
      (q:ℤ) ∣ WithZero.log (Y.valuation E (y:E)) := by
  obtain ⟨y,inv,eq⟩ := VariableOrbitAdmissible.inverted θ (involutive E h) adm.2
  refine ⟨y,eq,?_⟩
  exact VariableExceptional.orders θ (xi_primitive E h)
    (VariableAwayFields.j_xi E h (xi_primitive E h).pow_eq_one)
    (hp.out.odd_of_ne_two (ne_of_gt h.odd)) (VariableAwayJointDisk.root E h hv)
    (VariableAwayJointDisk.scale E h hv br) (β:=β₀) rfl y inv
    (VariableOrbitSevenVirtual.orders_of_virtual adm.1 eq)

#print axioms signed

end
end Proofs.Beal.VariableOrbitRaySigned
