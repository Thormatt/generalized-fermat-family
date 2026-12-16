module

public import Proofs.Beal.VariableOrbitSafeFourier
public import Proofs.Beal.VariableOrbitRankArithmetic
import Mathlib.Tactic

/-! # The two possible shapes after the nonquadratic frequencies vanish -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomSafeShape
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open Finset
open VariableOrbitSafeFourier (invert isolate)
open VariableOrbitRankArithmetic (Preliminary)

variable {p q r : ℕ} [hp : Fact p.Prime] [hr : Fact r.Prime] [hq : Fact q.Prime]
    (a : Preliminary p q) (safe : p = 2*r+1) (ord : orderOf (q:ZMod r) = r-1)
    {K : Type*} [Field K] [CharP K q]
local notation "U" => (ZMod p)ˣ
local notation "F" => ZMod q

include a safe in
omit hr in
theorem odd : Odd r := by
  have eq : r = orderOf (q:ZMod p) := by have := a.size; omega
  exact eq.symm ▸ a.degree

variable (χ : (ZMod p)ˣ →* K) (π : ZMod q →+* K) (f : (ZMod p)ˣ → ZMod q)
    (big : ∃ i, χ i^2 ≠ 1) (zero : ∑ i, π (f i)*χ i = 0)

include a safe ord big zero

theorem recover (par : ∀ i, π (f (-i)) = χ (-1) * π (f i)) (i : U) :
    π (f i) = π (f 1) * χ (i^r) := by
  have scaled (x : U) : (2*(r:K))*π (f x) =
      (∑ u, π (f u)*χ u^r) * χ (x^r) := by
    rw [←invert safe χ π f big par,isolate safe (odd a safe) ord a.odd χ π f zero,
      ← map_pow,inv_pow]
    rcases VariableOrbitSafeSimple.sign safe x with e|e <;> rw [e] <;> simp
  have nr : (r:K) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff K q,Nat.prime_dvd_prime_iff_eq hq.out hr.out]
    intro eq
    subst q
    rw [ZMod.natCast_self,orderOf_zero] at ord
    have := hr.out.one_lt
    omega
  have nt : (2:K)≠0 := by
    rw [←Nat.cast_two,Ne,CharP.cast_eq_zero_iff K q]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by have := a.large;omega)
  apply mul_left_cancel₀ (mul_ne_zero nt nr)
  rw [scaled,←mul_assoc (2*(r:K)),scaled,one_pow,map_one,mul_one]

theorem odd_row (sign : χ (-1) = -1) (par : ∀ i, f (-i) = -f i) (i : U) :
    f i = (legendreSym p ((i:ZMod p).val:ℤ):F)*f 1 := by
  have symm (x : U) : π (f (-x)) = χ (-1)*π (f x) := by rw [par,sign,map_neg,neg_one_mul]
  have pow : (i:ZMod p)^r = (legendreSym p ((i:ZMod p).val:ℤ):ZMod p) := by
    rw [legendreSym.eq_pow, Int.cast_natCast, ZMod.natCast_zmod_val, show p/2=r by omega]
  have nz : (((i:ZMod p).val:ℤ):ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    exact i.ne_zero
  apply π.injective
  rw [recover a safe ord χ π f big zero symm i]
  rcases legendreSym.eq_one_or_neg_one p nz with e|e
  · have one : i^r = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val,pow,e,Int.cast_one,Units.val_one])
    rw [one,e,Int.cast_one,map_one,mul_one,one_mul]
  · have neg : i^r = -1 := Units.ext (by
      rw [Units.val_pow_eq_pow_val,pow,e,Int.cast_neg,Int.cast_one,Units.val_neg,Units.val_one])
    rw [neg,sign,e,Int.cast_neg,Int.cast_one,neg_one_mul,map_neg,mul_neg_one]

theorem even_row (sign : χ (-1) = 1) (par : ∀ i, f (-i) = f i) (i : U) : f i = f 1 := by
  have symm (x : U) : π (f (-x)) = χ (-1)*π (f x) := by rw [par,sign,one_mul]
  apply π.injective
  rw [recover a safe ord χ π f big zero symm i]
  rcases VariableOrbitSafeSimple.sign safe i with e|e
  · rw [e,map_one,mul_one]
  · rw [e,sign,mul_one]

#print axioms recover
#print axioms odd_row
#print axioms even_row

end
end Proofs.Beal.VariableOrbitRoomSafeShape
