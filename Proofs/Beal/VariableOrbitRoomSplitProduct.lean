module

public import Proofs.Beal.VariableOrbitCMGroupDet
import Mathlib.Tactic

/-! # An exact product in a characteristic zero splitting domain -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomSplitProduct
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitCMGroupDet (conv)
open scoped Classical
variable {N : ℕ} [NeZero N]
local notation "U" => (ZMod N)ˣ
variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

def eig (t : U → ℤ) (χ : DirichletCharacter R N) : R := ∑ u : U, (t u : R) * χ (u : ZMod N)

def action (X : Matrix U U ℤ) (e : DirichletCharacter R N → R) : Prop :=
  ∀ (χ : DirichletCharacter R N) (i : U),
    ∑ j : U, (X i j : R) * χ (j : ZMod N) = χ (i : ZMod N) * e χ

omit [IsDomain R] [CharZero R] in
theorem convolution (t : U → ℤ) : action (R:=R) (conv t) (eig t) := by
  intro χ i
  rw [eig,mul_sum]
  symm
  apply Fintype.sum_bijective (fun u => i*u) (Group.mulLeft_bijective i)
  intro u
  simp only [conv,Matrix.of_apply,mul_div_cancel_left,Units.val_mul,map_mul]
  ring


variable [HasEnoughRootsOfUnity R (Monoid.exponent (ZMod N)ˣ)]
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 3200000

theorem determinant_of_action {X : Matrix U U ℤ} {e : DirichletCharacter R N → R}
    (hX : action X e) : (X.det:R) = ∏ χ : DirichletCharacter R N, e χ := by
  let φ : U ≃ DirichletCharacter R N := (DirichletCharacter.mulEquiv_units R N).some.symm.toEquiv
  let T : Matrix U U R := Matrix.of fun i j => φ j (i : ZMod N)
  let S : Matrix U U R := Matrix.of fun i j => φ i ((j⁻¹ : U) : ZMod N)
  have inv : T * S = Matrix.diagonal (fun _ => (N.totient:R)) := by
    ext i j
    simp only [Matrix.mul_apply,T,S,Matrix.of_apply,←map_mul]
    rw [Equiv.sum_comp φ (fun χ : DirichletCharacter R N => χ ((i:ZMod N) * ↑(j⁻¹:U))),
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
  have diag : (Int.castRingHom R).mapMatrix X * T = T * Matrix.diagonal (fun j => e (φ j)) := by
    ext i j
    rw [Matrix.mul_apply,Matrix.mul_diagonal]
    exact hX (φ j) i
  have hd := congrArg Matrix.det diag
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,← RingHom.map_det,
    Equiv.prod_comp φ e,mul_comm T.det] at hd
  exact mul_right_cancel₀ nt hd

theorem det (t : U → ℤ) : ((conv t).det:R) = ∏ χ : DirichletCharacter R N, eig t χ :=
  determinant_of_action (convolution t)


#print axioms determinant_of_action
#print axioms det

end
end Proofs.Beal.VariableOrbitRoomSplitProduct
