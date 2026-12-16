module

public import Proofs.Beal.VariableOrbitRankProduct
public import Proofs.Beal.VariableOrbitRayOrbitSum
import Mathlib.Tactic

/-! # Translating a residue relation by Frobenius and sign

The orbit hypothesis allows both a full orbit and two orbits interchanged
by negation. The relation may have any finite number of terms.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankOrbit
noncomputable section

open Finset VariableOrbitRayOrbitSum
open VariableOrbitRayWildAxis (ray map_ray)
set_option maxHeartbeats 1000000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K I : Type*} [Field K] {w : K}
local notation "P" => ZMod p
local notation "Q" => ZMod q

omit hq in
theorem direction (size : 2*orderOf ((q:P)^2) = p-1) {b : P} (nz : b ≠ 0) :
    ∃ n : ℕ, (q:P)^n = b ∨ (q:P)^n = -b := by
  have e : (b^2)^orderOf ((q:P)^2) = 1 := by
    rw [← pow_mul, size, ZMod.pow_card_sub_one_eq_one nz]
  let _ : NeZero (orderOf ((q:P)^2)) := ⟨by have := hp.out.one_lt; omega⟩
  obtain ⟨n,_,eq⟩ := (IsPrimitiveRoot.orderOf ((q:P)^2)).eq_pow_of_pow_eq_one e
  rw [pow_right_comm] at eq
  exact ⟨n,sq_eq_sq_iff_eq_or_eq_neg.mp eq⟩

theorem inverse (hw : IsPrimitiveRoot w p) (x : P) :
    phase w (-x) = (phase w x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← add hw.pow_eq_one]
  simp [phase]

def tangent (w : K) (x : P) : K := ray (phase w x)

theorem neg (hw : IsPrimitiveRoot w p) (x : P) : tangent w (-x) = -tangent w x := by
  unfold tangent
  rw [inverse hw]
  exact VariableOrbitRankProduct.invert _ (pow_ne_zero _ (hw.ne_zero hp.out.ne_zero))

omit hq in
theorem move (hw : IsPrimitiveRoot w p) (x : P) (n : ℕ) :
    phase w ((q:P)^n*x) = (phase w x)^(q^n) := by
  rw [mul_comm,mul hw.pow_eq_one,phase,←Nat.cast_pow,ZMod.val_natCast]
  exact pow_eq_pow_of_modEq (Nat.mod_modEq _ _)
    (by rw [phase,pow_right_comm,hw.pow_eq_one,one_pow])

variable [Algebra (ZMod q) K] [Fintype I]
local notation "ι" => algebraMap (ZMod q) K

theorem translate (size : 2*orderOf ((q:P)^2) = p-1)
    (f : P → K) (parity : ∀ x, f (-x) = -f x)
    (act : ∀ x n, f ((q:P)^n*x) = (f x)^(q^n))
    (x : I → P) (c : I → Q) (h : ∑ i, ι (c i) * f (x i) = 0)
    {b : P} (nz : b ≠ 0) : ∑ i, ι (c i) * f (b*x i) = 0 := by
  let _ : CharP K q := (CharP.charP_iff_prime_eq_zero hq.out).mpr
    (by rw [←map_natCast ι,ZMod.natCast_self,map_zero])
  obtain ⟨n,eq⟩ := direction size nz
  have fixed (v : Q) : iterateFrobenius K q n (ι v) = ι v := by
    rw [← ZMod.natCast_zmod_val v,map_natCast,map_natCast]
  have eqn := congrArg (iterateFrobenius K q n) h
  simp only [map_sum,map_mul,fixed,map_zero,iterateFrobenius_def,← act] at eqn
  rcases eq with eq|eq
  · rwa [eq] at eqn
  · simpa only [eq,neg_mul,parity,mul_neg,sum_neg_distrib,neg_eq_zero] using eqn

theorem all (hw : IsPrimitiveRoot w p) (size : 2*orderOf ((q:P)^2) = p-1)
    (x : I → P) (c : I → Q) (h : ∑ i, ι (c i) * tangent w (x i) = 0)
    {b : P} (nz : b ≠ 0) : ∑ i, ι (c i) * tangent w (b*x i) = 0 := by
  apply translate size (tangent w) (neg hw) _ x c h nz
  intro a n
  let _ : CharP K q := (CharP.charP_iff_prime_eq_zero hq.out).mpr
    (by rw [←map_natCast ι,ZMod.natCast_self,map_zero])
  rw [tangent, tangent, move hw, ←iterateFrobenius_def, ←iterateFrobenius_def, map_ray]

#print axioms direction
#print axioms neg
#print axioms translate
#print axioms all

end
end Proofs.Beal.VariableOrbitRankOrbit
