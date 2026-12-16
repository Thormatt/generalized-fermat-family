module

public import Proofs.Beal.VariableOrbitClassGlobal
public import Proofs.Beal.VariableOrbitJacobiLinearSum
import Mathlib.Tactic

/-! # Action on all inverted q-classes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitClassMinus
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open NumberField VariableClassAction
open VariableOrbitRaySlopeCharacter (aut root)
variable {p q : ℕ} [hp : Fact p.Prime]
local notation "U" => (ZMod p)ˣ
open VariableOrbitJacobiLinear
open VariableQuotient (j jO)
variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {p} ℚ K] {z : K} (hz : IsPrimitiveRoot z p)
include hz

theorem fixed (large : 2<p) (odd : Odd q) (s : U) {L : ℕ → ℕ} (test : Certificate q s L)
    {C : ClassGroup (𝓞 K)} (kill : C^q=1) (inv : action K (j K).toRingEquiv C=C⁻¹) :
    action K (aut K s) C=C :=
  VariableOrbitJacobiLinearSum.fixed hz odd s test (VariableOrbitClassGlobal.weighted hz large C) kill inv

theorem minus (large : 2<p) (odd : Odd q) {L : ℕ → ℕ} (test : Certificate q (-1:U) L)
    {C : ClassGroup (𝓞 K)} (kill : C^q=1) (inv : action K (j K).toRingEquiv C=C⁻¹) :
    C=1 := by
  have h := fixed hz large odd (-1) test kill inv
  rw [VariableOrbitJacobiConjugate.conjugation hz,inv] at h
  have two : C^2=1 := by rw [sq]; exact (congrArg (C * ·) h.symm).trans (mul_inv_cancel C)
  rw [←orderOf_eq_one_iff,←Nat.dvd_one,←odd.coprime_two_right]
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one kill) (orderOf_dvd_of_pow_eq_one two)

#print axioms fixed
#print axioms minus

end
end Proofs.Beal.VariableOrbitClassMinus
