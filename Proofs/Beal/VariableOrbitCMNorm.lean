module

public import Proofs.Beal.VariableOrbitCMIntegral
import Mathlib.Tactic

/-! # Root differences in fields containing an odd prime cyclotomic subfield -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMNorm
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8500

open NumberField

open IntermediateField Algebra

variable {K : Type} [Field K] [NumberField K] {p : ℕ} [hp : Fact p.Prime]

set_option backward.isDefEq.respectTransparency.types false in
theorem root {ζ : K} (hζ : IsPrimitiveRoot ζ p) (big : 2<p) {m : ℕ}
    (dim : Module.finrank ℚ K = (p-1)*m) :
    norm ℤ (hζ.toInteger - 1) = (p:ℤ)^m := by
  let μ := IntermediateField.AdjoinSimple.gen ℚ ζ
  let _ : NumberField ℚ⟮ζ⟯ := of_intermediateField _
  let _ := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hμ : IsPrimitiveRoot μ p := IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ
  have hm := Module.finrank_mul_finrank ℚ ℚ⟮ζ⟯ K
  rw [IsCyclotomicExtension.Rat.finrank p ℚ⟮ζ⟯, Nat.totient_prime hp.out,dim] at hm
  have deg := Nat.mul_left_cancel (by omega : 0<p-1) hm
  rw [← deg, ← hμ.norm_toInteger_sub_one_of_prime_ne_two' big.ne',
    norm_eq_iff ℤ (Sₘ := K) (Rₘ := ℚ) le_rfl, map_sub, map_one, RingOfIntegers.map_mk,
    show ζ - 1 = algebraMap ℚ⟮ζ⟯ K (μ - 1) by rfl,
    ← norm_norm (S := ℚ⟮ζ⟯), Algebra.norm_algebraMap, map_pow, map_pow,
    ← norm_localization ℤ (nonZeroDivisors ℤ) (Sₘ := ℚ⟮ζ⟯),
    map_sub (algebraMap _ _), RingOfIntegers.map_mk, map_one]

theorem difference {x y : 𝓞 K} (hx : IsPrimitiveRoot (x:K) p) (big : 2<p) {m : ℕ}
    (dim : Module.finrank ℚ K = (p-1)*m) (rel : y*x=x^2-1) :
    (norm ℤ y).natAbs = p^m := by
  have h₂ := hx.pow_of_coprime 2 ((Nat.coprime_primes Nat.prime_two hp.out).mpr big.ne)
  have eq : x^2 = h₂.toInteger := by apply Subtype.ext; rfl
  have ux : IsUnit x := hx.toInteger_isPrimitiveRoot.isUnit hp.out.ne_zero
  have nm : (norm ℤ x).natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp (ux.map (norm ℤ))
  have e := congrArg (fun t : 𝓞 K => (norm ℤ t).natAbs) rel
  rw [map_mul, Int.natAbs_mul,nm,mul_one,eq,root h₂ big dim,Int.natAbs_pow,Int.natAbs_natCast] at e
  exact e

#print axioms root
#print axioms difference

end
end Proofs.Beal.VariableOrbitCMNorm
