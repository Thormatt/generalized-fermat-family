module

public import Proofs.Beal.VariableDiagonalSieve
import all Proofs.Beal.VariableSlopeSieve
import Mathlib.Tactic

/-! # Restrict both diagonal obligations to the actual q² slope

The required simultaneous powers are unchanged. Their exclusion is used
only for pairs with q² dividing the difference of the left bases.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitDiagonalRestricted
open NumberField VariableScalarLift VariableRealFactor VariableRealUnit VariableQuotient
open VariableSlopeSieve (RamifiedSieve equal_unit)
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
variable {z : K} (hz : IsPrimitiveRoot z p)

def Diagonal (q : ℕ) : Prop :=
  ∀ {a b u : ℤ}, IsCoprime a b → a+b = u^q → (q:ℤ)^2 ∣ a-b →
    (∃ y : O K, quadratic hz a b = (4-delta hz)*y^q) → False

def Ramified (q : ℕ) : Prop :=
  ∃ k m : ℕ, (p-1)*k+1 = q*m ∧ ∀ {a b u : ℤ}, IsCoprime a b →
    a+b = (p:ℤ)^(q-1)*u^q → (q:ℤ)^2 ∣ a-b →
    (∃ y : O K, (p:O K)^(2*k)*quadratic hz a b = (4-delta hz)*y^q) → False

structure Tests (q : ℕ) : Prop where
  coprime : q.Coprime (p-1)
  diagonal : EqualException p q 0 → Diagonal hz q
  axis : AxisException p q → RamifiedSieve hz q 1
  ramified : EqualException p q 1 → Ramified hz q

omit hq [IsCMField K] in
theorem of_tests (t : VariableDiagonalSieve.Tests hz q) : Tests hz q where
  coprime := t.coprime
  diagonal bad _ _ _ h hs _ := t.diagonal bad h hs
  axis := t.axis
  ramified bad := by
    obtain ⟨k,m,eq,test⟩ := t.ramified bad
    exact ⟨k,m,eq,fun h hs _ => test h hs⟩

include hz in
theorem rule_out_ramified (sieve : Ramified hz q)
    (hpo : Odd p) (cop : q.Coprime p) (classes : NormClasses q K)
    (detect : UnitDetection q K) {a b c u : ℤ}
    (hab : IsCoprime a b) (he : a^p+b^p=c^q) (ram : (p:ℤ) ∣ a+b)
    (hs : a+b = (p:ℤ)^(q-1)*u^q) (ha : (q:ℤ)^2 ∣ a-b) : False := by
  obtain ⟨k,m,hk,sieve⟩ := sieve
  have hr : ¬ (q:ℤ) ∣ a^2 := by
    have prime := Nat.prime_iff_prime_int.mp hq.out
    intro h
    have h₁ := prime.dvd_of_dvd_pow h
    have h₂ := (dvd_pow_self (q:ℤ) (by decide : 2 ≠ 0)).trans ha
    exact prime.not_isUnit (hab.isUnit_of_dvd' h₁ ((dvd_sub_right h₁).mp h₂))
  apply sieve hab hs ha
  apply VariableSlopeSieve.extract hz hpo cop classes detect hab he ram hk (equal_unit hz hpo) hr
  have ha' := map_dvd (Int.castRingHom (O K)) ha
  simp only [Int.coe_castRingHom,Int.cast_pow,Int.cast_sub,Int.cast_natCast] at ha'
  rw [quadratic,Int.cast_pow]
  convert dvd_mul_of_dvd_left ha' ((delta hz-3)*(a:O K)-(b:O K)) using 1
  ring

#print axioms of_tests
#print axioms rule_out_ramified

end
end Proofs.Beal.VariableOrbitDiagonalRestricted
