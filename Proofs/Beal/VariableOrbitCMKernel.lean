module

public import Proofs.Beal.VariableOrbitCMProjection
public import Proofs.Beal.VariableOrbitCMPure
import Mathlib.Tactic

/-! # A single integral kernel for the projected matrix -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMKernel
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open Finset
open VariableAwayFields (Range exponent residue_square)
open VariableOrbitCMGroupDet (conv)
open VariableOrbitCMProjection (H indicator translate A X matrix)
open VariableOrbitCMFloor (t)
open VariableOrbitCMPure (s)

section General
variable {N : ℕ} [NeZero N]
local notation "U" => (ZMod N)ˣ

def delta (u : U) : ℤ := if u = 1 then 1 else 0

omit [NeZero N] in
theorem diagonal (a : ℤ) :
    (Matrix.diagonal (fun _ => a) : Matrix U U ℤ) = conv (fun u => a * delta u) := by
  ext i j
  simp only [conv, Matrix.of_apply, delta, Matrix.diagonal_apply, div_eq_one, mul_ite,
    mul_one, mul_zero, eq_comm]

omit [NeZero N] in
theorem unit : (1 : Matrix U U ℤ) = conv delta := by
  simpa only [Matrix.diagonal_one,one_mul] using (diagonal (N:=N) 1)

omit [NeZero N] in
theorem plus (f g : U → ℤ) : conv f + conv g = conv (fun u => f u + g u) := rfl

omit [NeZero N] in
theorem minus (f g : U → ℤ) : conv f - conv g = conv (fun u => f u - g u) := rfl

theorem times (f g : U → ℤ) :
    conv f * conv g = conv (fun u => ∑ v, f v * g (u / v)) := by
  ext i j
  rw [Matrix.mul_apply]
  symm
  apply Fintype.sum_bijective (fun u => i*u) (Group.mulLeft_bijective i)
  intro u
  simp only [conv, Matrix.of_apply, mul_div_cancel_left, div_mul_eq_div_div]

theorem move (a : U) (g : U → ℤ) :
    translate a * conv g = conv (fun u => g (u/a)) := by
  rw [translate,times]
  congr 1
  funext u
  simp [ite_mul]

theorem average (G : Subgroup U) [DecidablePred (· ∈ G)] (g : U → ℤ) :
    indicator G * conv g = conv (fun u => ∑ v : G, g (u / v.val)) := by
  rw [indicator,times]
  congr 1
  funext u
  simp only [ite_mul,one_mul,zero_mul,← sum_filter]
  exact sum_subtype (p:=fun v : U => v ∈ G) (univ.filter (· ∈ G))
    (fun _ => by simp) (fun v : U => g (u/v))

end General

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (h : Range p q)
local notation "U" => (ZMod (p*q))ˣ

def x (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (u : (ZMod (p*q))ˣ) : ℤ :=
  ((q:ℤ)-1)*t q u - (∑ v : H p q, t q (u / v.val)) + s p u

theorem weight (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    X p q (t q) (s p) = conv (x p q) := by
  rw [X,sub_mul,average]
  ext i j
  rw [Matrix.add_apply,Matrix.sub_apply, Matrix.diagonal_mul]
  rfl

def fold (f : U → ℤ) (u : U) : ℤ :=
  f u - f (-u) + (f (-exponent h * u) - f (exponent h * u))

theorem action (f : U → ℤ) : A h * conv f = conv (fold h f) := by
  have inv : (-exponent h)⁻¹ = -exponent h := by
    apply inv_eq_of_mul_eq_one_right
    rw [neg_mul_neg]
    exact Units.ext (residue_square h)
  rw [A,mul_assoc,sub_mul,one_mul,move,minus,add_mul,one_mul,move,plus]
  congr 1
  funext u
  simp only [fold,div_eq_mul_inv,inv,inv_neg,inv_one,mul_neg,mul_one,neg_neg,neg_mul,mul_comm,one_mul]

def kernel (u : U) : ℤ :=
  4 * delta u + fold h (fun v => x p q v - delta v) u

theorem matrix_eq : matrix h (t q) (s p) = conv (kernel h) := by
  have rearrange : matrix h (t q) (s p) =
      Matrix.diagonal (fun _ => (4:ℤ)) + A h * (X p q (t q) (s p) - 1) := by
    rw [matrix,mul_sub,mul_one]
    abel
  rw [rearrange,weight,unit,minus,action,diagonal,plus]
  rfl

#print axioms times
#print axioms weight
#print axioms action
#print axioms matrix_eq

end
end Proofs.Beal.VariableOrbitCMKernel
