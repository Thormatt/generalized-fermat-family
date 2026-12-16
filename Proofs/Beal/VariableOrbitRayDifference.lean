module

public import Proofs.Beal.VariableCharacter
import Mathlib.Tactic

/-! # Exact Frobenius difference for a signed weighted digit

Without fixed coefficients the difference has two further terms, from
the shift and the total moment. For prime-field coefficients only the
first normalized moment remains. The conclusion also holds at shift zero.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayDifference
open Finset VariableCharacter
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

variable {L : Type*} [Field L] {q : ℕ} [hq : Fact q.Prime] [CharP L q]

theorem raw {s G B M b : L} (first : B = G - G^q) (digit : b = 2*(s*G^q-M)) :
    b^q - b = 2*((s^q-s)*G^q-s^q*B^q-(M^q-M)) := by
  have two : (2:L)^q=2 := by rw [←frobenius_def,map_ofNat]
  rw [digit,mul_pow,two,sub_pow_char,mul_pow,first,sub_pow_char]
  ring

theorem fixed {s G B M b : L} (first : B = G - G^q) (digit : b = 2*(s*G^q-M))
    (hs : s^q=s) (hB : B^q=B) (hM : M^q=M) :
    b^q-b = -2*s*B := by
  rw [raw first digit,hs,hB,hM]
  ring

theorem shift_fixed {E : L} (h : E^q=E) : (shift q E)^q = shift q E := by
  rw [shift,sub_pow_char,h,sum_pow_char]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [inv_pow,←frobenius_def,map_natCast]

variable {I : Type*} (t : Finset I) (weight : I → ℤ) (x : I → L)

theorem difference (E : L) {v : ℕ → L}
    (mom : ∀ j < q/2, combine t weight x (moment q j) = v j)
    (hs : (shift q E)^q=shift q E) (hv : ∀ j < q/2, (v j)^q=v j) :
    (combine t weight x (signedDigit q E))^q - combine t weight x (signedDigit q E) =
      -2*shift q E*v 0 := by
  have pos : 0<q/2 := by have := hq.out.two_le; omega
  have first := combine_first t weight x hq.out
  rw [mom 0 pos] at first
  have digit := combine_digit t weight x hq.out E
  rw [sum_congr rfl (fun i hi => mom i (mem_range.mp hi))] at digit
  apply fixed first digit hs (hv 0 pos)
  rw [sum_pow_char]
  exact sum_congr rfl fun i hi => hv _ (mem_range.mp hi)

#print axioms raw
#print axioms fixed
#print axioms difference

end
end Proofs.Beal.VariableOrbitRayDifference
