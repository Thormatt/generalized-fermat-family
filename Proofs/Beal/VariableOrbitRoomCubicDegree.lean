module

public import Proofs.Beal.VariableOrbitRoomCubicOrient
public import Proofs.Beal.VariableOrbitRankInfinityReduction
import Mathlib.Tactic

/-! # The oriented cross ratio has more than four Frobenius conjugates -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicDegree
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 7400

open VariableOrbitRoomCubicOrient (C)
open VariableOrbitRankInfinityReduction (Red UnitsLift)
open Polynomial (X)
open scoped Polynomial

variable {K : Type*} [Field K] {p q : ℕ} [hp : Fact p.Prime] {w : K}

theorem square (hw : IsPrimitiveRoot w p) (big : 32 < p) : IsPrimitiveRoot (w^2) p :=
  hw.pow_of_coprime 2 (hp.out.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm

theorem den (hw : IsPrimitiveRoot w p) (big : 32 < p) :
    w^2*(1+(w^2)^4) ≠ 0 := by
  have hz := square hw big
  refine mul_ne_zero (hz.ne_zero (by omega)) ?_
  intro eq
  have e : (w^2)^8=1 := by linear_combination ((w^2)^4-1)*eq
  exact (Nat.not_dvd_of_pos_of_lt (by decide : 0<8) (by omega : 8<p)) (hz.dvd_of_pow_eq_one _ e)

theorem C_inv (hw : IsPrimitiveRoot w p) (big : 32 < p) : C w⁻¹ = C w := by
  have nz := hw.ne_zero (by omega)
  apply (div_eq_div_iff (den hw.inv big) (den hw big)).mpr
  field_simp
  ring

theorem red {R L : Type*} [CommRing R] [Field L] {π : R →+* K} {ι : R →+* L}
    (ok : UnitsLift π) (hw : IsPrimitiveRoot w p) (big : 32 < p)
    {v : L} (r : Red π ι v w) : Red π ι (C v) (C w) := by
  have z := r.pow 2
  exact ((((((Red.one.add z).add (z.pow 2)).add (z.pow 3)).add
    (z.pow 4)).add (z.pow 5)).add (z.pow 6)).div (z.mul (Red.one.add (z.pow 4))) ok (den hw big)

private def poly (c : K) : K[X] :=
  1+X+X^2+X^3+X^4+X^5+X^6-Polynomial.C c * (X*(1+X^4))

variable [Fact q.Prime] [CharP K q]

theorem outside (hw : IsPrimitiveRoot w p) (big : 32 < p)
    (degree : Odd (orderOf (q:ZMod p))) (size : 2*orderOf (q:ZMod p)=p-1) :
    C w ^ (q^4) ≠ C w := by
  intro bad
  have hz := square hw big
  let a (i : Fin 7) := (w^2)^((q^4)^i.val)
  have span : orderOf ((q:ZMod p)^4) = orderOf (q:ZMod p) :=
    Nat.Coprime.orderOf_pow ((Nat.coprime_two_right.mpr degree).pow_right 2)
  have lt (i : Fin 7) : i.val < orderOf ((q:ZMod p)^4) := by omega
  have inj : Function.Injective a := by
    intro i j eq
    have ord : orderOf (w^2) = p := hz.eq_orderOf.symm
    have live := orderOf_pos_iff.mp (show 0<orderOf (w^2) by omega)
    have e := live.pow_eq_pow_iff_modEq.mp eq
    rw [ord,←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow] at e
    exact Fin.ext (pow_injOn_Iio_orderOf (lt i) (lt j) e)
  let σ := iterateFrobenius K q 4
  have fix : σ (C w) = C w := bad
  have ev (i : ℕ) : (poly (C w)).eval ((w^2)^((q^4)^i)) = 0 := by
    induction i with
    | zero =>
      simp only [pow_zero,pow_one,poly,Polynomial.eval_sub,Polynomial.eval_add,
        Polynomial.eval_one,Polynomial.eval_X,Polynomial.eval_pow,
        Polynomial.eval_mul,Polynomial.eval_C]
      unfold C
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ (den hw big)).symm
    | succ i ih =>
      have e := Polynomial.eval_map_apply (p := poly (C w)) σ ((w^2)^((q^4)^i))
      have keep : (poly (C w)).map σ = poly (C w) := by simp [poly,fix]
      rw [keep,ih,map_zero] at e
      rw [pow_succ (q^4) i,pow_mul]
      exact e
  have zero : poly (C w) = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ inj (fun i => ev i.val)
    rw [Fintype.card_fin]
    unfold poly
    compute_degree
    decide
  have e := congrArg (Polynomial.eval (0:K)) zero
  simp [poly] at e

theorem good (hw : IsPrimitiveRoot w p) (big : 32 < p)
    (degree : Odd (orderOf (q:ZMod p))) (size : 2*orderOf (q:ZMod p)=p-1) :
    C w ≠ 0 ∧ 1-C w ≠ 0 ∧ 2*C w-1 ≠ 0 := by
  let σ := iterateFrobenius K q 4
  have ne : σ (C w) ≠ C w := outside hw big degree size
  refine ⟨fun e => ne (by rw [e,map_zero]), fun e => ne (by
    rw [←sub_eq_zero.mp e,map_one]),?_⟩
  intro e
  have eq := sub_eq_zero.mp e
  have two : (2:K)≠0 := by intro z; simp [z] at eq
  have f := congrArg σ eq
  rw [map_mul,map_ofNat,map_one] at f
  exact ne (mul_left_cancel₀ two (f.trans eq.symm))

#print axioms outside
#print axioms good
#print axioms C_inv
#print axioms red
end
end Proofs.Beal.VariableOrbitRoomCubicDegree
