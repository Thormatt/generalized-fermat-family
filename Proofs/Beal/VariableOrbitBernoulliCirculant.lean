module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-! # Product formula for a circulant split by a primitive root -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBernoulliCirculant
noncomputable section
open Finset Matrix
variable {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} [NeZero n]

def V (n : ℕ) [NeZero n] (z : R) : Matrix (ZMod n) (ZMod n) R :=
  Matrix.of fun i j => (z^i.val)^j.val

theorem regular {z : R} (hz : IsPrimitiveRoot z n) : (V n z).det ≠ 0 := by
  let e := (ZMod.finEquiv n).toEquiv
  have val (i : Fin n) : (e i).val = i.val := by
    cases n with
    | zero => exact Fin.elim0 i
    | succ n => rfl
  have mat : (V n z).submatrix e e = vandermonde (fun i : Fin n => z^i.val) := by
    ext i j
    change (z^(e i).val)^(e j).val = (z^i.val)^j.val
    rw [val,val]
  rw [←det_submatrix_equiv_self e, mat, det_vandermonde_ne_zero_iff]
  exact fun i j h => Fin.ext (hz.pow_inj i.isLt j.isLt h)

omit [IsDomain R] in
theorem diagonalize {z : R} (hz : IsPrimitiveRoot z n) (v : ZMod n → R) :
    V n z * circulant v = diagonal (fun i : ZMod n =>
      ∑ a : ZMod n, v a * (z^i.val)^a.val) * V n z := by
  ext i j
  rw [diagonal_mul, Matrix.mul_apply, sum_mul]
  symm
  apply Fintype.sum_equiv (Equiv.addRight j)
  intro a
  change v a * (z^i.val)^a.val * (z^i.val)^j.val =
    (z^i.val)^(a+j).val * v (a+j-j)
  rw [add_sub_cancel_right,ZMod.val_add,mul_assoc,←pow_add,mul_comm]
  have ht : (z^i.val)^n = 1 := by rw [pow_right_comm, hz.pow_eq_one, one_pow]
  rw [pow_eq_pow_of_modEq (Nat.mod_modEq _ _) ht]

theorem determinant {z : R} (hz : IsPrimitiveRoot z n) (v : ZMod n → R) :
    (circulant v).det = ∏ i : ZMod n, ∑ a : ZMod n, v a * (z^i.val)^a.val := by
  have eq := congrArg Matrix.det (diagonalize hz v)
  rw [det_mul, det_mul, det_diagonal, mul_comm (V n z).det] at eq
  exact mul_right_cancel₀ (regular hz) eq

theorem product {z : R} (hz : IsPrimitiveRoot z n) (v : ℕ → R) :
    (circulant (fun i : ZMod n => v i.val)).det =
      ∏ i ∈ range n, ∑ a ∈ range n, v a * (z^i)^a := by
  rw [determinant hz, ←(ZMod.finEquiv n).toEquiv.prod_comp
    (fun i => ∑ a : ZMod n, v a.val * (z^i.val)^a.val), ←Fin.prod_univ_eq_prod_range]
  have val (i : Fin n) : (ZMod.finEquiv n i).val = i.val := by
    cases n with
    | zero => exact Fin.elim0 i
    | succ n => rfl
  refine prod_congr rfl fun i _ => ?_
  rw [←(ZMod.finEquiv n).toEquiv.sum_comp, ←Fin.sum_univ_eq_sum_range]
  simp only [RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, val]

#print axioms regular
#print axioms diagonalize
#print axioms product

end
end Proofs.Beal.VariableOrbitBernoulliCirculant
