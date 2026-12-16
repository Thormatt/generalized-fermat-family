module

public import Proofs.Beal.VariableOrbitProgressionConvolution
import Mathlib.Tactic

/-! # Odd exponents for a safe conductor

When p = 2r+1 with r odd prime and q primitive modulo r, the powers
of q reach every odd exponent modulo 2r except r. A vanishing character
sum on the conductor group therefore vanishes at all those powers.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSafeSimple
open Finset
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6400

variable {p q r : ℕ} [hp : Fact p.Prime] [hr : Fact r.Prime] [hq : Fact q.Prime]
    (safe : p=2*r+1) (ro : Odd r) (ord : orderOf (q:ZMod r)=r-1) (odd : Odd q)
    {K : Type*} [Field K]

local notation "U" => (ZMod p)ˣ

include safe in
omit hr in
theorem period (i : U) : i^(2*r)=1 := by
  rw [show 2*r=p-1 by omega,←ZMod.card_units]
  exact pow_card_eq_one

include safe in
omit hr in
theorem sign (i : U) : i^r=1 ∨ i^r= -1 := by
  have e : ((i:ZMod p)^r)^2 = 1^2 := by
    rw [one_pow,←pow_mul,mul_comm,←Units.val_pow_eq_pow_val,period safe,Units.val_one]
  have f := sq_eq_sq_iff_eq_or_eq_neg.mp e
  simpa only [←Units.val_inj,Units.val_pow_eq_pow_val,Units.val_one,Units.val_neg] using f

include ro ord odd in
omit hq in
theorem exponent {k : ℕ} (lt : k<r) (ne : 2*k+1 ≠ r) :
    ∃ n : ℕ, 2*k+1 ≡ q^n [MOD 2*r] := by
  let _ : NeZero (r-1) := ⟨by have := hr.out.one_lt;omega⟩
  have nz : ((2*k+1:ℕ):ZMod r) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    rintro ⟨a,e⟩
    have : a < 2 := by
      by_contra! lo
      have := Nat.mul_le_mul_left r lo
      omega
    interval_cases a <;> simp at e
    omega
  obtain ⟨n,_,e⟩ := (IsPrimitiveRoot.iff_orderOf.mpr ord).eq_pow_of_pow_eq_one
    (ZMod.pow_card_sub_one_eq_one nz)
  refine ⟨n,(Nat.modEq_and_modEq_iff_modEq_mul ro.coprime_two_left).mp ⟨?_,?_⟩⟩
  · exact (Nat.odd_iff.mp (show Odd (2*k+1) from ⟨k,rfl⟩)).trans
      (Nat.odd_iff.mp odd.pow).symm
  rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow]
  exact e.symm

variable (χ : (ZMod p)ˣ →* K)

include safe in
theorem kernel (big : ∃ i : U, χ i ^ 2 ≠ 1) (x : U) (e : χ x ^ 2 = 1) :
    x=1 ∨ x= -1 := by
  have a : (x:ZMod p)^2=1 := by
    by_contra h
    have b : ((x:ZMod p)^2)^r=1 := by
      rw [←pow_mul,←Units.val_pow_eq_pow_val,period safe,Units.val_one]
    have prim : IsPrimitiveRoot ((x:ZMod p)^2) r :=
      IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime b h)
    obtain ⟨i,bad⟩ := big
    have c : ((i:ZMod p)^2)^r=1 := by
      rw [←pow_mul,←Units.val_pow_eq_pow_val,period safe,Units.val_one]
    obtain ⟨n,_,hn⟩ := prim.eq_pow_of_pow_eq_one c
    have d : (x^2)^n = i^2 := Units.ext (by simp only [Units.val_pow_eq_pow_val,hn])
    exact bad (by rw [←map_pow,←d,map_pow,map_pow,e,one_pow])
  have f := sq_eq_sq_iff_eq_or_eq_neg.mp (a.trans (one_pow 2).symm)
  simpa only [←Units.val_inj,Units.val_one,Units.val_neg] using f

variable [CharP K q] (π : ZMod q →+* K) (f : (ZMod p)ˣ → ZMod q)
include safe ro ord odd

theorem vanish (zero : ∑ i : U, π (f i) * χ i=0)
    {k : ℕ} (lt : k<r) (ne : 2*k+1 ≠ r) :
    ∑ i : U, π (f i) * χ i ^ (2*k+1)=0 := by
  obtain ⟨n,a⟩ := exponent ro ord odd lt ne
  have h := congrArg (iterateFrobenius K q n) zero
  simp only [map_sum,map_zero,map_mul,iterateFrobenius_def,
    ←map_pow π,ZMod.pow_card_pow] at h
  refine (sum_congr rfl fun i _ => ?_).trans h
  rw [pow_eq_pow_of_modEq a (show χ i ^ (2*r)=1 by rw [←map_pow,period safe,map_one])]

#print axioms exponent
#print axioms kernel
#print axioms vanish

end
end Proofs.Beal.VariableOrbitSafeSimple
