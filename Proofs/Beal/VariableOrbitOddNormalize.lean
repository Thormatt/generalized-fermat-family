module

public import Proofs.Beal.VariableOrbitOddResidue
public import Proofs.Beal.VariableOrbitOddEvaluation
public import Proofs.Beal.VariableOrbitOddInverse
import Mathlib.Tactic

/-! # Identify the quotient digit with the difference of normalized carries -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddNormalize
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial Finset
open VariableOrbitOddMoment (digit)
open VariableOrbitOddHarmonic (slope last)
open VariableOrbitOddHomogeneous (diff form)
open VariableOrbitOddInverse (inverse value values)
open VariableOrbitOddEvaluation (evaluation)
open VariableOrbitOddSlopeDegree (part)
variable {q : ℕ} [hq : Fact q.Prime] {R : Type*} [Field R] [Algebra (ZMod q) R]
    {a b A B : ℤ}

theorem base (a b : ℤ) (t : R) :
    aeval t (part q b a) = ((b:R)+a*t^q)*(a+b*t^q) := by
  let _ : CharP R q := (CharP.charP_iff_prime_eq_zero hq.out).mpr
    (VariableOrbitOddResidue.zero (q:=q))
  have rat (u : ℤ) : (u:R)^q=u := by
    have e := congrArg (algebraMap (ZMod q) R) (ZMod.pow_card (u:ZMod q))
    simpa only [map_pow,map_intCast] using e
  rw [value,add_pow_char,mul_pow,rat b,rat a]

theorem ratio (nz : (a:ZMod q) ≠ 0) {t : R} (nt : t ≠ 0)
    (den : aeval t (part q b a) ≠ 0) :
    aeval t (diff q a b A B) / aeval t (part q b a) =
      digit (slope q a b) (last q a b A B) t := by
  rw [base] at den
  obtain ⟨nh,nk⟩ := mul_ne_zero_iff.mp den
  have inv : (a:R)+b*(t⁻¹)^q ≠ 0 := by
    intro h
    have r := congrArg (fun x => t^q*x) h
    rw [mul_zero,inv_pow,mul_add,mul_left_comm (t^q) (b:R),mul_inv_cancel₀ (pow_ne_zero q nt),
      mul_one,mul_comm (t^q),add_comm] at r
    exact nh r
  calc
    _ = (form q (a:R) b A B 1 t / (a+b*t^q)) -
          (form q (a:R) b A B t 1 / (b+a*t^q)) := by
        rw [base,values,sub_div,mul_div_mul_right _ _ nk,mul_comm ((b:R)+a*t^q) ((a:R)+b*t^q),
          mul_div_mul_right _ _ nh]
    _ = _ := by
        rw [inverse _ _ _ _ _ _ nt,evaluation nz b A B t nk,evaluation nz b A B t⁻¹ inv,
          add_sub_add_left_eq_sub,digit]

#print axioms base
#print axioms ratio

end
end Proofs.Beal.VariableOrbitOddNormalize
