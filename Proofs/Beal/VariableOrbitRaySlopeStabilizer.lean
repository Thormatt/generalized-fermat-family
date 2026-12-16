module

public import Proofs.Beal.VariableOrbitRayQuotientClass
import Mathlib.Tactic

/-! # Scalar periods and the stabilizer of the inverted q-torsion -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRaySlopeStabilizer
open NumberField VariableClassAction
open VariableQuotient (j)
open VariableOrbitRayQuotientClass (Fixed Eigen)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {K : Type*} [Field K] [NumberField K] {σ : K ≃+* K} {q k d : ℕ}
    {x : ClassGroup (𝓞 K)}

theorem iterate (e : action K σ x = x^d) (k : ℕ) :
    action K (σ^k) x = x^(d^k) := by
  induction k with
  | zero => rw [pow_zero,pow_zero,map_one,MulAut.one_apply,pow_one]
  | succ k ih =>
    rw [pow_succ' σ,map_mul,MulAut.mul_apply,ih,map_pow,e,←pow_mul,pow_succ']

theorem stabilize (kill : x^q=1) (e : action K σ x=x^d)
    (period : (d:ZMod q)^k=1) : action K (σ^k) x = x := by
  have h : d^k ≡ 1 [MOD q] :=
    (ZMod.natCast_eq_natCast_iff _ _ q).mp (by rw [Nat.cast_pow,period,Nat.cast_one])
  rw [iterate e,pow_eq_pow_of_modEq h kill,pow_one]

variable [IsCMField K]
local notation "J" => AlgEquiv.toRingEquiv (j K)

/-- The scalar can vary with the class as long as its period divides k. -/
theorem pointwise (h : ∀ x : ClassGroup (𝓞 K), x^q=1 → action K J x=x⁻¹ →
    ∃ d : ℕ, action K σ x=x^d ∧ (d:ZMod q)^k=1) : Fixed q (σ^k) := by
  intro x kill inv
  obtain ⟨d,e,period⟩ := h x kill inv
  exact stabilize kill e period

theorem fixed (eig : Eigen q σ d) (period : (d:ZMod q)^k=1) :
    Fixed q (σ^k) :=
  pointwise fun x kill inv => ⟨d,eig x kill inv,period⟩

theorem generated {C : ClassGroup (𝓞 K)}
    (span : ∀ x : ClassGroup (𝓞 K), x^q=1 → action K J x=x⁻¹ → ∃ a : ℕ, x=C^a)
    (e : action K σ C=C^d) : Eigen q σ d := by
  intro x kill inv
  obtain ⟨a,rfl⟩ := span x kill inv
  rw [map_pow,e,pow_right_comm]

theorem commute (σ : K ≃+* K) : Commute J σ := by
  let φ : K →+* ℂ := Classical.choice (inferInstance : Nonempty _)
  apply RingEquiv.ext
  intro y
  apply φ.injective
  change φ (j K (σ y)) = φ (σ (j K y))
  rw [IsCMField.complexEmbedding_complexConj]
  exact (IsCMField.complexEmbedding_complexConj K (φ.comp σ.toRingHom) y).symm

/-- A character with trivial kernel on the inverted q-torsion can read off
the action there. No condition on its kernel outside that subgroup is used. -/
theorem quotient {A : Type*} [CommGroup A] (χ : ClassGroup (𝓞 K) →* A)
    (detect : ∀ x : ClassGroup (𝓞 K), x^q=1 → action K J x=x⁻¹ → χ x=1 → x=1)
    (step : ∀ x : ClassGroup (𝓞 K), x^q=1 → action K J x=x⁻¹ →
      χ (action K σ x) = χ x ^ d) : Eigen q σ d := by
  intro y kill inv
  have h : action K J (action K σ y) = (action K σ y)⁻¹ := by
    rw [←MulAut.mul_apply,←map_mul,(commute σ).eq,map_mul,MulAut.mul_apply,inv,map_inv]
  apply div_eq_one.mp
  apply detect
  · rw [div_pow,←map_pow,kill,map_one,pow_right_comm y d q,kill,one_pow,div_one]
  · rw [map_div,h,map_pow,inv,inv_pow,inv_div_inv,inv_div]
  · rw [map_div,step y kill inv,map_pow,div_self']

#print axioms iterate
#print axioms pointwise
#print axioms fixed
#print axioms generated
#print axioms quotient
end
end Proofs.Beal.VariableOrbitRaySlopeStabilizer
