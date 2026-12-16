module

public import Proofs.Beal.VariableOrbitGaussTraceLift
public import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Tactic

/-! # A single trace character controls all the residue exponents -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitGaussTraceResidue

noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {R : Type*} [CommRing R] {z : R} {M : Type*} [Field M]

/-- Every multiplicative lift from the units of M is fixed by the cardinality power. -/
theorem fixed [Finite M] (c : Mˣ →* Rˣ) (x : Mˣ) :
    (c x:R)^(Nat.card M) = (c x:R) := by
  have h := congrArg c (pow_card_eq_one' (x:=x))
  rw [map_pow,map_one,Nat.card_units] at h
  have e : (c x:R)^(Nat.card M-1) = 1 := by
    rw [←Units.val_pow_eq_pow_val,h,Units.val_one]
  have a := congrArg (fun t : R => t * (c x:R)) e
  simpa only [←pow_succ,Nat.sub_add_cancel (Nat.card_pos (α:=M)),one_mul] using a

theorem fixed_inverse [Finite M] (c : Mˣ →* Rˣ) (x : Mˣ) :
    (↑((c x)⁻¹):R)^(Nat.card M) = (↑((c x)⁻¹):R) :=
  fixed (c⁻¹) x

theorem inverse [Finite M] (φ : R →+* M) (c : Mˣ →* Rˣ)
    {k : ℕ} (le : k ≤ Nat.card M-1)
    (residue : ∀ x : Mˣ, φ (c x) * (x:M)^k=1) (x : Mˣ) :
    φ (↑((c x)⁻¹):R) * (x:M)^(Nat.card M-1-k)=1 := by
  have h : φ (↑((c x)⁻¹):R) = (x:M)^k := by
    calc
      _ = φ (↑((c x)⁻¹):R) * (φ (c x) * (x:M)^k) := by rw [residue,mul_one]
      _ = _ := by rw [←mul_assoc,←map_mul,Units.inv_mul,map_one,one_mul]
  let _ := Fintype.ofFinite M
  rw [h,←pow_add,Nat.add_sub_of_le le,Nat.card_eq_fintype_card,
    FiniteField.pow_card_sub_one_eq_one _ x.ne_zero]

variable {q : ℕ} [hq : Fact q.Prime] {ξ : R}

theorem associated_inverse [IsDomain R] (hξ : IsPrimitiveRoot ξ q) :
    Associated (ξ^(q-1)-1) (ξ-1) :=
  (hξ.associated_sub_one_pow_sub_one_of_coprime (by
    rw [Nat.coprime_comm]
    exact Nat.coprime_self_sub_right hq.out.one_lt.le |>.mpr (Nat.coprime_one_right _))).symm

open Polynomial in
theorem associated [IsDomain R] (hξ : IsPrimitiveRoot ξ q) :
    Associated ((ξ-1)^(q-1)) (q:R) := by
  rw [← eval_one_cyclotomic_prime (R:=R) (p:=q),
    cyclotomic_eq_prod_X_sub_primitiveRoots hξ,eval_prod]
  simp only [eval_sub,eval_X,eval_C]
  rw [← Nat.totient_prime hq.out,←hξ.card_primitiveRoots,←Finset.prod_const]
  refine Associated.prod _ _ _ fun η mem => ?_
  obtain ⟨i,_,cop,eq⟩ := hξ.isPrimitiveRoot_iff.mp (isPrimitiveRoot_of_mem_primitiveRoots mem)
  rw [← eq]
  simpa using (hξ.associated_sub_one_pow_sub_one_of_coprime cop).neg_right

variable {p : ℕ} [Fact p.Prime] {w : M}

theorem rotate (hw : IsPrimitiveRoot w p) (b i : (ZMod p)ˣ) :
    w ^ ((↑(b*i):ZMod p).val) = (w^(b:ZMod p).val)^(i:ZMod p).val := by
  rw [Units.val_mul,ZMod.val_mul,←pow_eq_pow_mod _ hw.pow_eq_one,pow_mul]

/-- The place labelled by b*i has inverse power exponent i*(#M-1)/p. -/
theorem character [Finite M] (hz : IsPrimitiveRoot z p) (hw : IsPrimitiveRoot w p)
    (dv : p ∣ Nat.card M-1) (b : (ZMod p)ˣ) :
    ∃ c : Mˣ →* Rˣ, c ≠ 1 ∧ (∀ x, (c x:R)^(Nat.card M)=(c x:R)) ∧
      ∀ (i : (ZMod p)ˣ) (φ : R →+* M), φ z = w ^ ((↑(b*i):ZMod p).val) →
        ∀ x : Mˣ, φ (c x) * (x:M)^((i:ZMod p).val*((Nat.card M-1)/p))=1 := by
  obtain ⟨c,nc,hc⟩ := VariableOrbitGaussTraceLift.lift hz
    (hw.pow_of_coprime _ (ZMod.val_coe_unit_coprime b)) dv
  refine ⟨c,nc,fixed c,?_⟩
  intro i φ hφ x
  obtain ⟨n,h,e⟩ := hc x
  rw [h,map_pow,hφ,rotate hw,pow_right_comm _ _ n,mul_comm (i:ZMod p).val,
    pow_mul,←mul_pow,e,one_pow]

#print axioms fixed
#print axioms fixed_inverse
#print axioms inverse
#print axioms associated_inverse
#print axioms associated
#print axioms rotate
#print axioms character
end
end Proofs.Beal.VariableOrbitGaussTraceResidue
