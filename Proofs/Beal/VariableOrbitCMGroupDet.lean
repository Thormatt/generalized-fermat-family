module

public import Proofs.Beal.VariableOrbitZeta
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Tactic

/-! # Integral convolution matrices on the units modulo N -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMGroupDet
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open Finset
open VariableOrbitZeta (Character)
open scoped Classical

variable {N : ℕ} [NeZero N]
local notation "U" => (ZMod N)ˣ

/-- Right translation by u in row i reads column i*u. -/
def conv (t : U → ℤ) : Matrix U U ℤ := Matrix.of fun i j => t (j / i)

def eig (t : U → ℤ) (χ : Character N) : ℂ := ∑ u : U, (t u : ℂ) * χ (u : ZMod N)

def Acts (X : Matrix U U ℤ) (e : Character N → ℂ) : Prop :=
  ∀ (χ : Character N) (i : U),
    ∑ j : U, (X i j : ℂ) * χ (j : ZMod N) = χ (i : ZMod N) * e χ

theorem convolution (t : U → ℤ) : Acts (conv t) (eig t) := by
  intro χ i
  rw [eig,mul_sum]
  symm
  apply Fintype.sum_bijective (fun u => i*u) (Group.mulLeft_bijective i)
  intro u
  simp only [conv,Matrix.of_apply,mul_div_cancel_left,Units.val_mul,map_mul]
  ring

theorem scalar (a : ℤ) : Acts (N:=N) (Matrix.diagonal fun _ => a) (fun _ => (a:ℂ)) := by
  intro χ i
  rw [sum_eq_single i,Matrix.diagonal_apply_eq,mul_comm]
  · intro j _ ne
    rw [Matrix.diagonal_apply_ne _ ne.symm,Int.cast_zero,zero_mul]
  · simp

variable {X Y : Matrix (ZMod N)ˣ (ZMod N)ˣ ℤ} {e f : Character N → ℂ}

theorem Acts.add (hX : Acts X e) (hY : Acts Y f) : Acts (X+Y) (fun χ => e χ + f χ) := by
  intro χ i
  simp only [Matrix.add_apply, Int.cast_add, add_mul, sum_add_distrib,hX χ i,hY χ i,mul_add]

theorem Acts.sub (hX : Acts X e) (hY : Acts Y f) : Acts (X-Y) (fun χ => e χ - f χ) := by
  intro χ i
  simp only [Matrix.sub_apply, Int.cast_sub, sub_mul, sum_sub_distrib,hX χ i,hY χ i,mul_sub]

theorem Acts.mul (hX : Acts X e) (hY : Acts Y f) : Acts (X*Y) (fun χ => e χ * f χ) := by
  intro χ i
  simp only [Matrix.mul_apply,Int.cast_sum,Int.cast_mul,sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum,hY χ,← mul_assoc]
  rw [← sum_mul,hX χ,mul_assoc]

theorem Acts.det (hX : Acts X e) : (X.det:ℂ) = ∏ χ : Character N, e χ := by
  let φ : U ≃ Character N := (DirichletCharacter.mulEquiv_units ℂ N).some.symm.toEquiv
  let T : Matrix U U ℂ := Matrix.of fun i j => φ j (i : ZMod N)
  let S : Matrix U U ℂ := Matrix.of fun i j => φ i ((j⁻¹ : U) : ZMod N)
  have inv : T * S = Matrix.diagonal (fun _ => (N.totient:ℂ)) := by
    ext i j
    simp only [Matrix.mul_apply,T,S,Matrix.of_apply,←map_mul]
    rw [Equiv.sum_comp φ (fun χ : Character N => χ ((i:ZMod N) * ↑(j⁻¹:U))),
      DirichletCharacter.sum_characters_eq,Matrix.diagonal_apply]
    have iff : ((i:ZMod N) * ↑(j⁻¹:U) = 1) ↔ i = j := by
      change (↑(i*j⁻¹) : ZMod N) = (↑(1:U) : ZMod N) ↔ _
      rw [Units.val_inj, mul_inv_eq_one]
    simp only [iff]
  have nt : T.det ≠ 0 := by
    have ntot := Nat.totient_pos.mpr (NeZero.pos N)
    have hd := congrArg Matrix.det inv
    rw [Matrix.det_mul,Matrix.det_diagonal] at hd
    intro bad
    rw [bad,zero_mul] at hd
    exact (prod_ne_zero_iff.mpr fun _ _ => Nat.cast_ne_zero.mpr ntot.ne') hd.symm
  have diag : (Int.castRingHom ℂ).mapMatrix X * T = T * Matrix.diagonal (fun j => e (φ j)) := by
    ext i j
    rw [Matrix.mul_apply,Matrix.mul_diagonal]
    exact hX (φ j) i
  have hd := congrArg Matrix.det diag
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,← RingHom.map_det,
    Equiv.prod_comp φ e,mul_comm T.det] at hd
  exact mul_right_cancel₀ nt hd

theorem det (t : U → ℤ) : ((conv t).det:ℂ) = ∏ χ : Character N, eig t χ :=
  (convolution t).det

#print axioms Acts.det
#print axioms det

end
end Proofs.Beal.VariableOrbitCMGroupDet
