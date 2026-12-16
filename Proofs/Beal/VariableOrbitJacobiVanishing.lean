module

public import Proofs.Beal.VariableOrbitJacobiCharacter
public import Proofs.Beal.VariableOrbitRaySlopeCharacter
import Mathlib.Tactic

/-! # Vanishing at the small conjugates of a Jacobi sum

After reduction the summand has the form x^a (1−x)^a. Every power sum
of degree below ℓ−1 vanishes, including the constant term.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiVanishing
open Finset NumberField VariableOrbitJacobiCharacter
open VariableOrbitRaySlopeCharacter (aut root)
noncomputable section
set_option maxHeartbeats 800000

variable {p ℓ : ℕ} [hp : Fact p.Prime] [hl : Fact ℓ.Prime]

theorem below {a b : ℕ} (low : a+b < ℓ-1) :
    ∑ x : ZMod ℓ, x^a*(1-x)^b = 0 := by
  induction b generalizing a with
  | zero =>
    simpa only [pow_zero,mul_one] using
      FiniteField.sum_pow_lt_card_sub_one (ZMod ℓ) a (by rw [ZMod.card]; omega)
  | succ b ih =>
    calc
      _ = ∑ x : ZMod ℓ, (x^a*(1-x)^b - x^(a+1)*(1-x)^b) := by
        apply sum_congr rfl
        intro x _
        rw [pow_succ,pow_succ]
        ring
      _ = 0 := by rw [sum_sub_distrib, ih (by omega), ih (by omega), sub_zero]

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {z : K} {hz : IsPrimitiveRoot z p} {φ : 𝓞 K →+* ZMod ℓ}
    {χ : MulChar (ZMod ℓ) (𝓞 K)}

theorem acts (hz : IsPrimitiveRoot z p) (i : (ZMod p)ˣ) :
    RingOfIntegers.mapRingEquiv (aut K i) hz.toInteger = hz.toInteger^(i : ZMod p).val :=
  Subtype.ext (root hz i)

theorem residue (hφ : IsPrimitiveRoot (φ hz.toInteger) p) (fit : Fits hz φ χ)
    (i : (ZMod p)ˣ) (x : ZMod ℓ) :
    φ (RingOfIntegers.mapRingEquiv (aut K i) (χ x)) =
      x^(((ℓ-1)/p)*(i : ZMod p).val) := by
  by_cases nx : x = 0
  · have d : 0 < (ℓ-1)/p :=
      Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hl.out.one_lt) (divides hφ)) hp.out.pos
    have v : (i : ZMod p).val ≠ 0 := (ZMod.val_ne_zero _).mpr i.ne_zero
    rw [nx,χ.map_zero,map_zero,map_zero,zero_pow (mul_ne_zero d.ne' v)]
  obtain ⟨n,e,r⟩ := fit (Units.mk0 x nx)
  change χ x = hz.toInteger^n at e
  change φ (χ x) = x^((ℓ-1)/p) at r
  rw [pow_mul,←r,e,map_pow,acts,map_pow,map_pow,pow_right_comm,map_pow]

theorem vanishes (hφ : IsPrimitiveRoot (φ hz.toInteger) p) (fit : Fits hz φ χ)
    (i : (ZMod p)ˣ) (small : 2*(i:ZMod p).val < p) :
    φ (RingOfIntegers.mapRingEquiv (aut K i) (jacobiSum χ χ)) = 0 := by
  have dv := divides hφ
  have d : 0 < (ℓ-1)/p :=
    Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hl.out.one_lt) dv) hp.out.pos
  simp only [jacobiSum,map_sum,map_mul,residue hφ fit]
  apply below
  rw [←Nat.mul_add,←two_mul]
  exact (Nat.mul_lt_mul_of_pos_left small d).trans_eq (Nat.div_mul_cancel dv)

#print axioms below
#print axioms acts
#print axioms residue
#print axioms vanishes

end
end Proofs.Beal.VariableOrbitJacobiVanishing
