module

public import Proofs.Beal.VariableOrbitJacobiDivisor
public import Proofs.Beal.VariableOrbitJacobiIdeal
public import Proofs.Beal.VariableOrbitJacobiAction
public import Proofs.Beal.VariableOrbitJacobiPlaces
public import Proofs.Beal.VariableOrbitRayQuotientPower
import Mathlib.Tactic

/-! # Jacobi annihilation and extraction on the ideal of a primitive solution -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiPower
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open NumberField VariableClassAction
open VariableOrbitRaySlopeCharacter (aut root)
variable {p q : ℕ} [hp : Fact p.Prime]
local notation "U" => (ZMod p)ˣ
open VariableOrbitJacobiInterface
open VariableQuotient (j jO)
variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {p} ℚ K] {z : K} (hz : IsPrimitiveRoot z p)
open VariableOrbitRayQuotientAction (X)
open FractionalIdeal VariableQuotient
open scoped nonZeroDivisors
include hz

theorem annihilate (large : 2<p) (hq : q≠0)
    {a b : ℤ} (hab : IsCoprime a b) {I : (FI K)ˣ}
    (hr : (I:FI K)^q=spanSingleton (𝓞 K)⁰ (X a b z)) :
    halfProduct K p (ClassGroup.mk K I)=1 := by
  apply VariableOrbitJacobiIdeal.lift K p I
  intro P support
  obtain ⟨ℓ,hl,φ,ker,hφ⟩ := VariableOrbitJacobiPlaces.split_of_coprime hq hz hab hr P support
  apply VariableOrbitJacobiMap.prime K p P
  exact VariableOrbitJacobiDivisor.principal hz P φ ker hφ large

theorem power (large : 2<p) (odd : Odd q) (cop : q.Coprime p)
    (s : U) {L : ℕ → ℕ} (test : Certificate q s L)
    {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1) (he : a^p+b^p=c^q) (hc : c≠0) :
    ∃ y : K, X a b (z^(s:ZMod p).val) / X a b z = y^q := by
  have hpo := hp.out.odd_of_ne_two large.ne'
  obtain ⟨I,hr,kill,inv⟩ := quotient_ideal hpo odd.pos.ne' hz hg he hc
  have ann := annihilate hz large odd.pos.ne' (coprime_inputs hp.out.ne_zero hg he) hr
  have fix := VariableOrbitJacobiAction.fixed hz odd s test ann kill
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

#print axioms annihilate
#print axioms power

end
end Proofs.Beal.VariableOrbitJacobiPower
