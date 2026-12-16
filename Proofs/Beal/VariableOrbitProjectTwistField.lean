module

public import Proofs.Beal.VariableOrbitProjectTwistGlobal
public import Proofs.Beal.VariableOrbitProjectRamified
import Mathlib.Tactic

/-! # The two class certificates rule out profiles on every conductor-scaled curve -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectTwistField
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

open NumberField VariableCover VariableLocalization VariableAmbient
open VariableOrbitProjectTwistGlobal (action fixed semiconj square cyclic)
open VariableOrbitProjectKernel (norm Cyclic)
open VariableOrbitProjectDescent (Profile)
open VariableAwayFields (xi xi_primitive)
open VariableOrbitRayTame (gal)
open VariableOrbitCompositeKill (Table)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [ho : Fact (Odd q)]
variable (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] [IsCMField B]
    {v : B} (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p)
    {K : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    (hw : IsPrimitiveRoot w p) (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
    {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    (recip : VariableOrbitRayReciprocity.Principal) (detect : VariableOrbitArtinDetect.Detect)
    {β : E} {n : ℕ} [IsDedekindDomain (Cover q (β^2))]
    (ne : β≠0) (scale : 2*β=(p:E)^n)
local notation "sm" => VariableOrbitRayTraceBranch.small E h hw
local notation "θ" => RingEquiv.toRingHom (VariableAwayFields.j E h)
local notation "σ₀" => RingEquiv.toRingHom (AlgEquiv.toRingEquiv (gal h E gen))
local notation "J₀" => ClassGroup (Cover q (β^2))
local notation "ρ₀" => rotateClass (d:=β^2) (xi E h) (IsPrimitiveRoot.pow_eq_one (xi_primitive E h))
local notation "j₀" => classMap q θ (square scale θ)
local notation "χ₀" => VariableSplitSigned.signedCharacter q (β:=β) rfl ne

include ne in
theorem negative : Cyclic q 2 ρ₀ j₀ :=
  cyclic scale ne (xi_primitive E h) (Nat.coprime_two_right.mpr ho.out)
    (VariableOrbitRaySigned.involutive E h)
    (VariableAwayFields.j_xi E h (xi_primitive E h).pow_eq_one)

include hv ord recip detect in
theorem contradiction (base : VariableQuotient.NoInvertedClasses q B) (table : Table h.ne.symm)
    {m : ℕ} (Z : J₀) (neg : norm j₀ 2 Z=1) (fix : classMap q σ₀ (square scale σ₀) Z=Z)
    (places : ∀ t, Profile (H:=PowerClasses q E) (K:=PowerClasses q (T q K))
      ρ₀ j₀ χ₀ Z ((q-1)*m) (powerMap q (sm t))) : False := by
  have c := negative E h ne scale
  have conj : Function.Semiconj (classMap q σ₀ (square scale σ₀)) ρ₀ ρ₀^[g] :=
    VariableSplitTameWeight.action (xi E h) (xi_primitive E h) g σ₀ (square scale σ₀)
      (VariableOrbitRayTame.raise h gen E (xi_primitive E h).pow_eq_one)
  have cm : Function.Commute σ₀ θ := fun x => (VariableOrbitRayTame.commute h gen E x).symm
  refine VariableOrbitProjectDescent.contradiction (H:=PowerClasses q E)
    (M:=fun _ : (ZMod p)ˣ => PowerClasses q (T q K)) (χ:=χ₀)
    (fun t => powerMap q (sm t)) c
    (VariableSplitTorsion.invariant _ (xi_primitive E h) rfl ne)
    conj (semiconj (square scale σ₀) (square scale θ) (square scale θ) cm) neg fix places
    (VariableOrbitProjectRamified.divide _ (xi_primitive E h) rfl ne θ (square scale θ) c) ?_
  intro i x le hx weight localTriv
  have sign := VariableOrbitProjectSupport.negative E h rfl ne (square scale θ)
    (fixed scale θ) hx
  exact VariableOrbitProjectClasses.vanish E h hv hw ord gen recip detect base table le
    (VariableOrbitProjectSupport.power E h rfl ne scale x sign) sign
    (by rw [action scale ne]; exact weight) localTriv

#print axioms negative
#print axioms contradiction

end
end Proofs.Beal.VariableOrbitProjectTwistField
