module

public import Proofs.Beal.VariableOrbitRayEvenConjugate
public import Proofs.Beal.VariableOrbitAdmissible
import Mathlib.Tactic

/-! # Elimination of even-weight relative units at arbitrary conductor pq -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayEvenUnit
open NumberField VariableCover VariableLocalization VariableDetection
open VariableExclusion (powerClass)
open VariableAwayFields (xi_primitive j_xi)
open VariableOrbitRayTame (gal)
noncomputable section
set_option maxHeartbeats 1200000

variable {q : ℕ} [hq : Fact q.Prime] [ho : Fact (Odd q)]
    {E : Type*} [Field E]

omit hq ho in
theorem iterate (σ J : E ≃+* E) {c : PowerClasses q E} {b : ℕ}
    (sign : powerMap q J.toRingHom c = c⁻¹)
    (eig : powerMap q σ.toRingHom c = c^b) (n : ℕ) :
    powerMap q (σ^n*J).toRingHom c = (c^(b^n))⁻¹ := by
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (powers q E) c
  induction n with
  | zero =>
    rw [pow_zero,one_mul,pow_zero,pow_one]
    exact sign
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    change powerMap q σ.toRingHom (powerMap q (σ^n*J).toRingHom (powerClass q y)) = _
    rw [ih,map_inv,map_pow,eig,← pow_mul,pow_succ']

variable [NumberField E]

omit hq in
theorem relative (J : E ≃+* E) {c : PowerClasses q E}
    (sign : powerMap q J.toRingHom c = c⁻¹)
    (u : (𝓞 E)ˣ) (rep : c = powerClass q (asUnit E u)) :
    c = relativeClass q J (u^((q+1)/2)) := by
  have eq : relativeClass q J u = c*c := by
    change powerClass q (asUnit E u / Units.map J.toMonoidHom (asUnit E u)) = _
    rw [_root_.map_div (powerClass q) (asUnit E u) (Units.map J.toMonoidHom (asUnit E u))]
    change powerClass q (asUnit E u) / powerMap q J.toRingHom (powerClass q (asUnit E u)) = _
    rw [← rep,sign,div_inv_eq_mul]
  rw [map_pow,eq,VariableOrbitAdmissible.halves]

variable {p g : ℕ} [hp : Fact p.Prime] [IsCyclotomicExtension {p*q} ℚ E]
    (h : VariableAwayFields.Range p q) (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
local notation "σ₀" => AlgEquiv.toRingEquiv (gal h E gen)
local notation "θ" => VariableAwayFields.j E h

/-- The tame half turn fixes the even line, so complex conjugation inverts
it. A relative unit class is fixed under the same complex conjugation. -/
theorem trivial {l : ℕ} (even : Even l) {c : PowerClasses q E}
    (sign : powerMap q (θ).toRingHom c = c⁻¹)
    (eig : powerMap q (σ₀).toRingHom c = c ^ (g^l:ℕ))
    (u : (𝓞 E)ˣ) (rep : c = powerClass q (asUnit E u)) : c = 1 := by
  have large := h.odd.trans_le (Nat.le_mul_of_pos_right p hq.out.pos)
  let _ : IsCMField E := IsCyclotomicExtension.Rat.isCMField E (S := {p*q}) ⟨p*q,rfl,large⟩
  have real : powerMap q (IsCMField.complexConj E).toRingHom c = c := by
    rw [relative θ sign u rep]
    exact relative_conjugate θ (xi_primitive E h) (j_xi E h (xi_primitive E h).pow_eq_one)
      (hp.out.odd_of_ne_two (ne_of_gt h.odd))
      ((Nat.coprime_primes hq.out hp.out).mpr h.ne) _
  have inv := iterate σ₀ θ sign eig ((q-1)/2)
  rw [VariableOrbitRayEvenConjugate.conjugation gen E h,
    pow_eq_pow_of_modEq (VariableOrbitRayEvenConjugate.even gen even) (VariableKernel.classes_exponent c),
    pow_one] at inv
  have e : c = c⁻¹ := real.symm.trans inv
  have sqr := eq_inv_iff_mul_eq_one.mp e
  exact (VariableOrbitAdmissible.halves c).symm.trans (by rw [sqr,one_pow])

#print axioms trivial

end
end Proofs.Beal.VariableOrbitRayEvenUnit
