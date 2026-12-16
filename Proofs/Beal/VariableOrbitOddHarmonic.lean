module

public import Proofs.Beal.VariableOrbitOddHomogeneous
public import Proofs.Beal.VariableOrbitOddMoment
public import Proofs.Beal.VariableOrbitProgressionHarmonic
import Mathlib.Tactic

/-! # Read the interior binomial coefficients as normalized harmonic digits -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddHarmonic
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitOddHomogeneous (bin)
open VariableOrbitProgressionHarmonic (tile scaled)
open VariableOrbitOddMoment (carry)

variable {q : ℕ} [hq : Fact q.Prime]
local notation "F" => ZMod q

theorem residue {i : ℕ} (hi : i ∈ Ico 1 q) :
    (-1:F)^i * (bin q i:F) * (i:F) = -1 := by
  cases i with
  | zero => simp at hi
  | succ j =>
    have r := congrArg (Int.castRingHom F) (scaled (mem_Ico.mp hi).2)
    have step : tile q (j+1) - tile q j = (-1:ℤ)^(j+1)*(bin q (j+1):ℤ) := by
      rw [tile,sum_Ico_succ_top (show 1≤j+1 by omega),tile,add_sub_cancel_left,bin]
    rw [step] at r
    simpa only [map_mul,map_pow,map_neg,map_one,map_natCast,map_add,ZMod.natCast_self,
      zero_mul,add_zero] using r

def slope (q : ℕ) [Fact q.Prime] (a b : ℤ) : ZMod q := -(b:ZMod q)/a
def last (q : ℕ) [Fact q.Prime] (a b A B : ℤ) : ZMod q := ((A:ZMod q)/a*b-B)/a

theorem entry {a b : ℤ} (nz : (a:F) ≠ 0) (d : F) {i : ℕ} (hi : i ∈ Ico 1 q) :
    (bin q i:F)*(b:F)^i*(a:F)^(q-i) = (a:F)*carry q (slope q a b) d i := by
  have lt := (mem_Ico.mp hi).2
  have ni : (i:F) ≠ 0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr
    (Nat.not_dvd_of_pos_of_lt (mem_Ico.mp hi).1 lt)
  rw [carry,ite_eq_right lt.ne,slope,div_pow,←neg_div,div_div]
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero i nz) ni)
  have pow : (a:F)^(q-i)*(a:F)^i = (a:F) := by
    rw [←pow_add,Nat.sub_add_cancel lt.le,ZMod.pow_card]
  have inv : (bin q i:F)*i = -((-1:F)^i) := by
    have e := residue hi
    have sq : (-1:F)^i * (-1:F)^i = 1 := by rw [←mul_pow,neg_mul_neg,one_mul,one_pow]
    linear_combination (-1:F)^i * e - ((bin q i:F)*i)*sq
  rw [mul_assoc (a:F) (_ / _),div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero i nz) ni)]
  rw [neg_eq_neg_one_mul (b:F),mul_pow]
  linear_combination (bin q i:F)*i*(b:F)^i*pow + ((a:F)*(b:F)^i)*inv

#print axioms residue
#print axioms entry

end
end Proofs.Beal.VariableOrbitOddHarmonic
