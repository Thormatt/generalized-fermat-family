module

public import Proofs.Beal.VariableOrbitCMLine
public import Proofs.Beal.VariableOrbitCMKernel
import Mathlib.Tactic

/-! # Parity conditions on null characters of the integral projection -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMLineSigns
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open Finset
open VariableAwayFields (Range exponent residue_square)
open VariableOrbitCMKernel (kernel x delta)
open VariableOrbitCMLine (zero)
open scoped Classical

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (h : Range p q)
local notation "U" => (ZMod (p*q))ˣ
variable (χ : (ZMod (p*q))ˣ →* (ZMod q)ˣ)

def value (f : U → ℤ) : ZMod q := ∑ u : U, (f u:ZMod q) * (χ u:ZMod q)

theorem rotate (f : U → ℤ) (a : U) (ha : a * a = 1) :
    value χ (fun u => f (a*u)) = (χ a:ZMod q) * value χ f := by
  unfold value
  rw [mul_sum]
  symm
  refine Fintype.sum_bijective _ (Group.mulLeft_bijective a) _ _ ?_
  intro u
  simp only [←mul_assoc,ha,one_mul,map_mul,Units.val_mul]
  ring

theorem projected (f : U → ℤ) :
    value χ (VariableOrbitCMKernel.fold h f) =
      (1-(χ (-1):ZMod q)) * (1+(χ (-exponent h):ZMod q)) * value χ f := by
  have sq : exponent h * exponent h = 1 := Units.ext (residue_square h)
  have first : value χ (fun u => f (-u)) = (χ (-1):ZMod q) * value χ f := by
    simpa only [neg_one_mul] using rotate χ f (-1) (by simp)
  have second := rotate χ f (-exponent h) (by rw [neg_mul_neg,sq])
  have third := rotate χ f (exponent h) sq
  have rel : (χ (exponent h):ZMod q) = (χ (-1):ZMod q) * (χ (-exponent h):ZMod q) := by
    rw [← Units.val_mul, ← map_mul, neg_one_mul, neg_neg]
  have decomp : value χ (VariableOrbitCMKernel.fold h f) =
      value χ f - value χ (fun u => f (-u)) +
        (value χ (fun u => f (-exponent h * u)) - value χ (fun u => f (exponent h * u))) := by
    simp only [value,VariableOrbitCMKernel.fold,Int.cast_sub,Int.cast_add,add_mul,sub_mul,
      sum_add_distrib,sum_sub_distrib]
  rw [decomp,first,second,third,rel]
  ring

theorem formula : value χ (kernel h) =
    4 + (1-(χ (-1):ZMod q)) * (1+(χ (-exponent h):ZMod q)) *
      value χ (fun u => x p q u - delta u) := by
  rw [← projected]
  have d : value χ (fun u => 4 * delta u) = 4 := by
    simp [value,delta,ite_mul,mul_ite]
  unfold value at *
  simp only [kernel,Int.cast_add,add_mul,sum_add_distrib]
  exact congrArg (· + _) d

theorem signs (oq : Odd q) (χ : U →* (ZMod q)ˣ) (hz : zero (kernel h) χ) :
    χ (-1) = -1 ∧ χ (-exponent h) = 1 ∧ χ (exponent h) = -1 := by
  change value χ (kernel h) = 0 at hz
  rw [formula] at hz
  have two : (2:ZMod q) ≠ 0 := by
    rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
    intro dvd
    exact hq.out.ne_one (Nat.eq_one_of_dvd_coprimes oq.coprime_two_right (dvd_refl q) dvd)
  have four : (4:ZMod q) ≠ 0 := by
    rw [show (4:ZMod q) = 2*2 by norm_num]
    exact mul_ne_zero two two
  have pm (a : U) (sq : a*a=1) : (χ a:ZMod q) = 1 ∨ (χ a:ZMod q) = -1 := by
    apply sq_eq_one_iff.mp
    rw [pow_two,←Units.val_mul,←map_mul,sq,map_one,Units.val_one]
  have a : χ (-1) = -1 := by
    apply Units.ext
    rcases pm (-1) (by simp) with eq|eq
    · rw [eq,sub_self,zero_mul,zero_mul,add_zero] at hz
      exact (four hz).elim
    · exact eq
  have b : χ (-exponent h) = 1 := by
    apply Units.ext
    rcases pm (-exponent h) (by rw [neg_mul_neg];exact Units.ext (residue_square h)) with eq|eq
    · exact eq
    · rw [eq,add_neg_cancel,mul_zero,zero_mul,add_zero] at hz
      exact (four hz).elim
  refine ⟨a,b,?_⟩
  calc
    _ = χ ((-1) * (-exponent h)) := by rw [neg_one_mul,neg_neg]
    _ = -1 := by rw [map_mul,a,b,mul_one]

#print axioms projected
#print axioms formula
#print axioms signs

end
end Proofs.Beal.VariableOrbitCMLineSigns
