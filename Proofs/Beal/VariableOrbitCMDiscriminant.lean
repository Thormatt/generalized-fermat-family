module

public import Proofs.Beal.VariableOrbitCMQuadratic
public import Proofs.Beal.VariableOrbitCMNorm
public import Proofs.Beal.VariableOrbitCMField
public import Proofs.Beal.VariableOrbitSemiprime
import Mathlib.Tactic

/-! # The absolute discriminants in the two quadratic steps -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMDiscriminant
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8500

open NumberField
open VariableAwayFields (Range z z_primitive xi xi_primitive)
open VariableOrbitRankInvolutions (τ τ_z τ_xi θ_xi)
open VariableOrbitRankSubfield (F θ₀)
open VariableOrbitRankCriterion (D)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : Range p q)

local notation "L" => F E h
local notation "B₀" => D E h
local notation "ι" => algebraMap (𝓞 L) (𝓞 E)
local notation "φ" => algebraMap (𝓞 B₀) (𝓞 L)

open VariableOrbitCMBasis (X Z primitive action tame_trace)
open VariableOrbitCMQuadratic (discr_step outside)
open VariableOrbitCMNorm (difference)

open scoped VariableOrbitUnits in
include h in
theorem full :
    (discr E).natAbs = p^((p-1)*(q-1)-(q-1))*q^((p-1)*(q-1)-(p-1)) := by
  let f := IsCyclotomicExtension.algEquiv {p*q} ℚ E (VariableOrbitUnits.E (p*q))
  rw [discr_eq_discr_of_algEquiv E f]
  exact VariableOrbitSemiprime.discriminant rfl h.ne.symm

variable [ho : Fact (Odd q)]
include ho

theorem upper : (discr E).natAbs = q^(p-1) * (discr L).natAbs^2 := by
  have big : 2<q := by have := hq.out.two_le; obtain ⟨j,hj⟩ := ho.out; omega
  have dim : Module.finrank ℚ E = (q-1)*(p-1) := by
    rw [IsCyclotomicExtension.Rat.finrank (p*q) E,
      Nat.totient_mul ((Nat.coprime_primes hp.out hq.out).mpr h.ne.symm),
      Nat.totient_prime hp.out,Nat.totient_prime hq.out,mul_comm]
  have out := outside L E big (xi_primitive E h) (τ E h) (VariableOrbitRankSubfield.fixed E h)
    (τ_xi E h)
  obtain ⟨a,ha⟩ := tame_trace E h
  obtain ⟨y,rel,eq⟩ := discr_step L E (x:=X E h) (VariableOrbitRankSubfield.degree E h)
    out (VariableOrbitCMIntegral.upper E h) ⟨φ a,ha⟩
  rw [difference (x:=X E h) (xi_primitive E h) big dim rel] at eq
  exact eq

theorem lower : (discr L).natAbs = p^((q-1)/2) * (discr B₀).natAbs^2 := by
  have dim : Module.finrank ℚ L = (p-1)*((q-1)/2) := by
    have even : 2 ∣ q-1 := by obtain ⟨k,hk⟩ := ho.out; omega
    rw [VariableOrbitCMField.degree E h, Nat.mul_div_assoc _ even]
  have out := outside B₀ L h.odd (primitive E h) (θ₀ E h) (VariableOrbitRankCriterion.fixed E h)
    (action E h)
  obtain ⟨y,rel,eq⟩ := discr_step B₀ L (x:=Z E h) (VariableOrbitRankCriterion.degree E h)
    out (VariableOrbitCMIntegral.lower E h) (VariableOrbitCMIntegral.lower_trace E h)
  rw [difference (x:=Z E h) (primitive E h) h.odd dim rel] at eq
  exact eq

#print axioms full
#print axioms upper
#print axioms lower

end
end Proofs.Beal.VariableOrbitCMDiscriminant
