module

public import Proofs.Beal.VariableOrbitRaySigned
import Mathlib.Tactic

/-! # The principal reciprocity input suffices on the canonical split embeddings -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayCanonical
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
open VariableOrbitRayFourier (phase primitive)
open VariableOrbitRayPrincipal (Principal)
open VariableOrbitRayCriterion (Weighted)
local notation "U" => (ZMod p)ˣ
variable {M : Type*} [Field M] [Finite M] [CharP M q] (i : ZMod q →+* M)

include hw in
theorem split : p ∣ q-1 :=
  hw.dvd_of_pow_eq_one _ (ZMod.pow_card_sub_one_eq_one (hw.ne_zero hp.out.ne_zero))

include hw in
theorem lt : p<q :=
  Nat.lt_of_le_of_lt (Nat.le_of_dvd (Nat.sub_pos_of_lt hq.out.one_lt) (split hw))
    (Nat.sub_lt hq.out.pos one_pos)

include h in
theorem dimension : Module.finrank ℤ (𝓞 E) = (p-1)*(q-1) := by
  rw [RingOfIntegers.rank,IsCyclotomicExtension.Rat.finrank (p*q) E,
    Nat.totient_mul ((Nat.coprime_primes hp.out hq.out).mpr h.ne.symm),
    Nat.totient_prime hp.out,Nat.totient_prime hq.out]

def small (d : U) := f E h (primitive hw d.ne_zero)

variable [Fact (Odd q)]
theorem weighted (recip : Principal p E) {c : PowerClasses q E}
    (live : c≠1) (adm : Admissible q β₀ (θ).toRingHom c) :
    Weighted i (small E h hw) c := by
  obtain ⟨y,rfl,orders⟩ := VariableOrbitRaySigned.signed E h hv br adm
  refine VariableOrbitRayGlobal.weighted (small E h hw)
    (z_primitive E h).toInteger_isPrimitiveRoot (xi_primitive E h).toInteger_isPrimitiveRoot
    hw (split hw) (fun d => f_xi E h (primitive hw d.ne_zero)) ?_
    i (dimension E h) recip live (fun Y _ => orders Y)
  intro d
  exact VariableOrbitRayResidue.red_z _ _ _ (f_z E h (primitive hw d.ne_zero))

#print axioms weighted

end
end Proofs.Beal.VariableOrbitRayCanonical
