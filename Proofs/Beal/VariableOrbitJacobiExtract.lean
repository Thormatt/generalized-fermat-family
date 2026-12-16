module

public import Proofs.Beal.VariableOrbitJacobiLinearSum
public import Proofs.Beal.VariableOrbitJacobiInversion
import all Proofs.Beal.VariableQuotient
import Mathlib.Tactic

/-! # Extract twisted and ordinary powers from residue weights -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiExtract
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
open VariableOrbitRayQuotientAction (X)
open FractionalIdeal VariableQuotient
open scoped nonZeroDivisors
include hz
theorem twist (large : 2<p) (odd : Odd q) (cop : q.Coprime p)
    (s : U) {L : ℕ → ℕ} (test : Certificate q s L)
    {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1) (he : a^p+b^p=c^q) (hc : c≠0) :
    ∃ y : K, X a b (z^(s:ZMod p).val) / X a b z = y^q := by
  have hpo := hp.out.odd_of_ne_two large.ne'
  obtain ⟨I,hr,kill,inv⟩ := quotient_ideal hpo odd.pos.ne' hz hg he hc
  have ann := VariableOrbitJacobiFull.annihilate hz large odd.pos.ne' (coprime_inputs hp.out.ne_zero hg he) hr
  have fix := VariableOrbitJacobiLinearSum.fixed hz odd s test ann kill
    (action_inverted K _ I inv)
  let σ := aut K s
  have principal : ClassGroup.mk K (ideal K σ I / I)=1 := by
    rw [map_div,←action_mk,div_eq_one]
    exact fix
  rw [ClassGroup.mk_eq_one_iff,FractionalIdeal.isPrincipal_iff] at principal
  obtain ⟨y,hy⟩ := principal
  have h := VariableOrbitRayQuotientAction.difference σ hr 1
  rw [pow_one,pow_one,hy,←map_pow] at h
  obtain ⟨e,heq⟩ := spanSingleton_eq_spanSingleton.mp h
  have nz := VariableOrbitRayQuotientAction.nonzero hpo hz he hc
  rw [←root hz]
  apply VariableOrbitRayQuotientPower.of_form hpo odd cop
  · rw [←VariableOrbitRayQuotientAction.map_X]
    exact div_ne_zero ((_root_.map_ne_zero σ).mpr nz) nz
  · simpa only [pow_one] using VariableOrbitRayQuotientAction.conjugate hz σ a b 1
  · rw [←VariableOrbitRayQuotientAction.map_X]
    exact ⟨e,y,heq.symm⟩

theorem power (large : 2<p) (odd : Odd q) (cop : q.Coprime p)
    {L : ℕ → ℕ} (test : Certificate q (-1:U) L)
    {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1) (he : a^p+b^p=c^q) (hc : c≠0) :
    ∃ y : K, X a b z=y^q := by
  apply VariableOrbitJacobiInversion.untwist (VariableOrbitRayQuotientAction.nonzero (hp.out.odd_of_ne_two large.ne') hz he hc)
    (VariableQuotient.conjugate_ratio hz a b) odd
  have t := twist hz large odd cop _ test hg he hc
  rw [←root hz,←VariableOrbitRayQuotientAction.map_X,VariableOrbitJacobiConjugate.conjugation hz] at t
  exact t

#print axioms twist
#print axioms power

end
end Proofs.Beal.VariableOrbitJacobiExtract
