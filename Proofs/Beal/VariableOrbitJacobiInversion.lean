module

public import Proofs.Beal.VariableOrbitJacobiPower
import all Proofs.Beal.VariableQuotient
import Mathlib.Tactic

/-! # Recover the untwisted power in arbitrary residue degree -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiInversion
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


theorem untwist {x : K} (nz : x≠0) (inv : j K x=x⁻¹) (odd : Odd q)
    (t : ∃ y : K, j K x / x=y^q) : ∃ y : K, x=y^q := by
  obtain ⟨y,e⟩ := t
  apply VariableQuotient.extract odd.coprime_two_right (y:=y⁻¹) nz
  rw [inv_pow,←e,inv,inv_div,div_inv_eq_mul,sq]

include hz in
theorem power (large : 2<p) (odd : Odd q) (cop : q.Coprime p)
    {L : ℕ → ℕ} (test : Certificate q (-1:U) L)
    {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1) (he : a^p+b^p=c^q) (hc : c≠0) :
    ∃ y : K, X a b z=y^q := by
  apply untwist (VariableOrbitRayQuotientAction.nonzero (hp.out.odd_of_ne_two large.ne') hz he hc)
    (VariableQuotient.conjugate_ratio hz a b) odd
  have t := VariableOrbitJacobiPower.power hz large odd cop _ test hg he hc
  rw [←root hz,←VariableOrbitRayQuotientAction.map_X,VariableOrbitJacobiConjugate.conjugation hz] at t
  exact t

#print axioms untwist
#print axioms power

end
end Proofs.Beal.VariableOrbitJacobiInversion
