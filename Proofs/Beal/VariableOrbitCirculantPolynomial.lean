module

public import Proofs.Beal.VariableOrbitCirculantUnit
public import Proofs.Beal.VariableOrbitGroupCoprime
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-! # A modular polynomial gcd and the integral circulant determinant -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCirculantPolynomial
open Matrix Polynomial Finset Multiplicative
open VariableOrbitCirculantUnit
noncomputable section

variable (n : ℕ) [NeZero n]

theorem unit_iff_coprime {R : Type*} [CommRing R] [Nontrivial R] (v : ℕ → R) :
    IsCoprime (∑ i ∈ range n, C (v i) * X^i) (X^n-1) ↔
      IsUnit (circulant (fun i : ZMod n => v i.val)).det := by
  let g := ofAdd (1 : ZMod n)
  have hg : orderOf g = n := (orderOf_ofAdd_eq_addOrderOf _).trans (ZMod.addOrderOf_one n)
  have hc : Fintype.card (Multiplicative (ZMod n)) = n :=
    (Fintype.card_congr toAdd).trans (ZMod.card n)
  rw [←unit_iff,←VariableOrbitGroupCoprime.criterion hg hc]
  apply iff_of_eq
  congr 1
  refine sum_congr rfl fun i hi => ?_
  simp only [coeff,g,toAdd_pow,toAdd_ofAdd,nsmul_eq_mul,mul_one,
    ZMod.val_natCast_of_lt (mem_range.mp hi)]

theorem integral (v : ℕ → ℤ) (q : ℕ) [Fact q.Prime] :
    IsCoprime (∑ i ∈ range n, C (v i : ZMod q) * X^i) (X^n-1) ↔
      ¬ (q : ℤ) ∣ (circulant (fun i : ZMod n => v i.val)).det := by
  let f := Int.castRingHom (ZMod q)
  have e : (circulant (fun i : ZMod n => (v i.val : ZMod q))).det =
      f (circulant (fun i : ZMod n => v i.val)).det := by
    rw [RingHom.map_det]
    rfl
  rw [unit_iff_coprime n (fun i => (v i : ZMod q)),isUnit_iff_ne_zero,e,
    ←ZMod.intCast_zmod_eq_zero_iff_dvd]
  rfl

theorem gcd_integral (v : ℕ → ℤ) (q : ℕ) [Fact q.Prime] :
    normalize (EuclideanDomain.gcd (∑ i ∈ range n, C (v i : ZMod q) * X^i) (X^n-1)) = 1 ↔
      ¬ (q : ℤ) ∣ (circulant (fun i : ZMod n => v i.val)).det := by
  rw [normalize_eq_one,EuclideanDomain.gcd_isUnit_iff,integral n v q]

#print axioms unit_iff_coprime
#print axioms integral
#print axioms gcd_integral
end
end Proofs.Beal.VariableOrbitCirculantPolynomial
