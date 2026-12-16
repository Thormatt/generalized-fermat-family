module

public import Proofs.Beal.VariableOrbitOddDeepTransform
public import Proofs.Beal.VariableOrbitOddDeepHarmonic
import Mathlib.Tactic

/-! # The second moment cannot vanish at an ordinary slope -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepSquare
open Finset
noncomputable section
set_option maxHeartbeats 1000000

variable {q : ℕ} [hq : Fact q.Prime]
local notation "F" => ZMod q
open VariableOrbitOddDeepDigit VariableOrbitOddDeepTransform
open VariableOrbitOddDeepEuler VariableOrbitOddDeepHarmonic
def T₂ (l : F) := ∑ x : F, x^2*l^x.val

def T₃ (l : F) := ∑ x : F, (x⁻¹)^3*l^x.val

theorem nonzero {l : F} (nl : l≠0) (ne : l≠1) (nm : l≠ -1) : T₂ l ≠ 0 := by
  intro h
  have e : (1-l)^2*T₂ l=l*(1+l) := square ne
  rw [h,mul_zero] at e
  exact nm (eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp e.symm).resolve_left nl))

theorem expand (l : F) {f : F → F} (kill : ∑ j : F, f j = 0) :
    (∑ j : F, f j * Z l j) =
    (∑ j : F, digit j * f j) - (∑ j : F, f j * l^j.val) / (1-l) := by
  simp only [Z,mul_add,←mul_div_assoc,mul_sub,mul_one,sum_add_distrib,
    ←sum_div,sum_sub_distrib,kill,zero_sub,neg_div,←sub_eq_add_neg]
  simp_rw [mul_comm (digit _)]

theorem left (hl : 3<q) {l : F} (nl : l≠0) (ne : l≠1) (nm : l≠ -1) :
    (∑ j : F, j^2 * Z l j) ≠ 0 := by
  rw [expand l (f:=fun j => j^2) (power hl 2 (by decide)),reflected hl,zero_sub]
  exact neg_ne_zero.mpr (div_ne_zero (nonzero nl ne nm) (sub_ne_zero.mpr ne.symm))

theorem right (hl : 3<q) {l : F} (h : T₃ l = 0) :
    (∑ j : F, (j⁻¹)^3 * Z l j) = Harmonic q := by
  rw [expand l (f:=fun j => (j⁻¹)^3) (inverse hl 3 (by decide))]
  unfold T₃ at h
  rw [h,zero_div,sub_zero]
  rfl

#print axioms left
#print axioms right

end
end Proofs.Beal.VariableOrbitOddDeepSquare
