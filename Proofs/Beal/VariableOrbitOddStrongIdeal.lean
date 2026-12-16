module

public import Proofs.Beal.VariableOrbitOddStrongSplit
import all Proofs.Beal.VariableQuotient
import Mathlib.Tactic

/-! # An ideal root appears from primitive-divisor data alone -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddStrongIdeal
open NumberField FractionalIdeal IsDedekindDomain VariableOrbitOddStrongLocal
open VariableQuotient (FI)
open VariableOrbitRayQuotientAction (X)
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1300000

variable {p q : ℕ} [hp : Fact p.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {p} ℚ K] {z : K} (hz : IsPrimitiveRoot z p)
    {a b : ℤ}

include hz

omit hp [IsCMField K] [IsCyclotomicExtension {p} ℚ K] in
theorem linear (hpo : Odd p) (nz : a^p+b^p≠0) : (a:K)+b*z≠0 :=
  VariableQuotient.linear_ne hpo hz (pow_one _).symm nz

omit hp [IsCMField K] [IsCyclotomicExtension {p} ℚ K] in
theorem nonzero (hpo : Odd p) (nz : a^p+b^p≠0) : X a b z ≠ 0 :=
  div_ne_zero (linear hz hpo nz) (linear hz hpo (by rwa [add_comm]))

theorem orders (hpo : Odd p) (hab : IsCoprime a b) (nz : a^p+b^p≠0)
    (good : Good p q a b) (P : HeightOneSpectrum (𝓞 K)) :
    (q:ℤ) ∣ WithZero.log (P.valuation K (X a b z)) := by
  by_cases hp : (p:𝓞 K) ∈ P.asIdeal
  · have fixed := VariableQuotient.fixed_valuation P (VariableQuotient.stable hz P hp)
      (X a b z)
    rw [X,VariableQuotient.conjugate_ratio hz,map_inv₀] at fixed
    have equal := congrArg WithZero.log fixed
    rw [WithZero.log_inv] at equal
    unfold X
    exact (show WithZero.log (P.valuation K (((a:K)+b*z)/((b:K)+a*z))) = 0 by omega) ▸ dvd_zero _
  have swap : b^p+a^p≠0 := by rwa [add_comm]
  rw [X,map_div₀,WithZero.log_div ((P.valuation K).ne_zero_iff.mpr (linear hz hpo nz))
    ((P.valuation K).ne_zero_iff.mpr (linear hz hpo swap))]
  exact dvd_sub (VariableOrbitOddStrongSplit.step hz hpo hab good P hp)
    (VariableOrbitOddStrongSplit.step hz hpo hab.symm good.swap P hp)

theorem root (hpo : Odd p) (hq : q≠0) (hab : IsCoprime a b) (nz : a^p+b^p≠0)
    (good : Good p q a b) :
    ∃ I : (FI K)ˣ, (I:FI K)^q=spanSingleton (𝓞 K)⁰ (X a b z) := by
  have hx := nonzero hz hpo nz
  have ns := spanSingleton_ne_zero_iff (S:=(𝓞 K)⁰) |>.mpr hx
  obtain ⟨I,hI,_⟩ := VariableQuotient.ideal_root hq ns (fun P => by
    rw [VariableQuotient.principal_count P hx]
    exact dvd_neg.mpr (orders hz hpo hab nz good P))
  have hi : I≠0 := by rintro rfl; rw [zero_pow hq] at hI; exact ns hI.symm
  exact ⟨Units.mk0 I hi,hI⟩

#print axioms nonzero
#print axioms orders
#print axioms root

end
end Proofs.Beal.VariableOrbitOddStrongIdeal
