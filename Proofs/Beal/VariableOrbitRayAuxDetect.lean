module

public import Proofs.Beal.VariableOrbitRayUnitTransfer
import Mathlib.Tactic

/-! # Restricted detection supplies the real class and the required roots -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayAuxDetect
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableRealFactor VariableRealUnit VariableUnits
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCMField K] {z : K} (hz : IsPrimitiveRoot z p)

/-- Require detection only for residues that occur in one of the two
scaled quadratic equations. The degenerate coprime input (1,0) is included. -/
def Test (q : ℕ) : Prop :=
  ∀ (e : Word p q) (y : O K) (r : ℤ), ¬ (q:ℤ)∣r →
    (q:O K)^2 ∣ (unitWord hz e:O K)*y^q-(r:O K) →
    ∀ {a b : ℤ}, IsCoprime a b → ∀ {H : O K}, H=1 ∨ H=delta hz → ∀ n : ℕ,
      (p:O K)^n * quadratic hz a b = H*((unitWord hz e:O K)*y^q) → e=0

def Detect (q : ℕ) : Prop :=
  ∀ {a b : ℤ}, IsCoprime a b → ∀ {H : O K}, H=1 ∨ H=delta hz →
    ∀ (n : ℕ) {ε : (O K)ˣ} {w : O K} {r : ℤ}, ¬ (q:ℤ)∣r →
      (q:O K)^2 ∣ (ε:O K)*w^q-(r:O K) →
      (p:O K)^n * quadratic hz a b = H*((ε:O K)*w^q) →
      ∃ y : O K, (p:O K)^n * quadratic hz a b = H*y^q

omit [IsCMField K] in
theorem independent (test : Test hz q) (e : Word p q)
    (power : ∃ w : (O K)ˣ, unitWord hz e=w^q) : e=0 := by
  obtain ⟨w,eq⟩ := power
  have trivial : (unitWord hz e : O K)*((w⁻¹ : (O K)ˣ) : O K)^q=1 := by
    rw [eq,Units.val_pow_eq_pow_val,←mul_pow,Units.mul_inv,one_pow]
  exact test e (w⁻¹ : (O K)ˣ) 1 (Nat.prime_iff_prime_int.mp hq.out).not_dvd_one
    (by rw [trivial,Int.cast_one,sub_self];exact dvd_zero _)
    (a:=1) (b:=0) isCoprime_one_left (H:=1) (.inl rfl) 0 (by rw [trivial];simp [quadratic])

variable [IsCyclotomicExtension {p} ℚ K]

theorem detect (odd : Odd q) (test : Test hz q) : Detect hz q := by
  intro a b hab H hH n ε w r hr cong eq
  obtain ⟨e,v,hv⟩ := representatives hz odd (independent hz test) ε
  have rep : (ε:O K)*w^q=(unitWord hz e:O K)*((v:O K)*w)^q := by
    rw [hv,Units.val_mul,Units.val_pow_eq_pow_val,mul_assoc,mul_pow]
  rw [rep] at cong eq
  have zero := test e _ r hr cong hab hH n eq
  exact ⟨(v:O K)*w,by simpa [zero,unitWord] using eq⟩

theorem classes (hl : 2<q) (idx : VariableOrbitRayUnitIndex.Index p K) (test : Test hz q) :
    NormClasses q K :=
  NormClasses.of_real (hq.out.coprime_iff_not_dvd.mpr
    (VariableOrbitRayUnitTransfer.of_independent hz hl idx (independent hz test)))

#print axioms independent
#print axioms detect
#print axioms classes

end
end Proofs.Beal.VariableOrbitRayAuxDetect
