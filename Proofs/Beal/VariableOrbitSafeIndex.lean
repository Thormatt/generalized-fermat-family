module

public import Proofs.Beal.VariableOrbitSafeParity
import Mathlib.Tactic

/-! # Pairing Frobenius orbits when q has index two modulo r -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSafeIndex
open Finset VariableOrbitSafeSimple
noncomputable section
set_option maxHeartbeats 1600000

variable {p q r u : ℕ} [hp : Fact p.Prime] [hr : Fact r.Prime] [hq : Fact q.Prime]
    (safe : p=2*r+1) (ro : Odd r) (ord : orderOf (q:ZMod r)=(r-1)/2) (odd : Odd q)
    (uo : Odd u) (switch : (u:ZMod r)^((r-1)/2)= -1)
local notation "U" => (ZMod p)ˣ

include ro ord in
omit hq in
theorem reach {a : ℕ} (ao : Odd a) (one : (a:ZMod r)^((r-1)/2)=1) (odd : Odd q) :
    ∃ n : ℕ, a ≡ q^n [MOD 2*r] := by
  let _ : NeZero ((r-1)/2) := ⟨by
    obtain ⟨k,e⟩ := ro
    have := hr.out.one_lt
    omega⟩
  obtain ⟨n,_,e⟩ := (IsPrimitiveRoot.iff_orderOf.mpr ord).eq_pow_of_pow_eq_one one
  refine ⟨n,(Nat.modEq_and_modEq_iff_modEq_mul ro.coprime_two_left).mp ⟨?_,?_⟩⟩
  · exact (Nat.odd_iff.mp ao).trans (Nat.odd_iff.mp odd.pow).symm
  rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow]
  exact e.symm

include ro ord odd uo switch in
omit hq in
theorem exponent {k : ℕ} (lt : k<r) (ne : 2*k+1 ≠ r) :
    (∃ n : ℕ, 2*k+1 ≡ q^n [MOD 2*r]) ∨
    (∃ n : ℕ, u*(2*k+1) ≡ q^n [MOD 2*r]) := by
  have nz : ((2*k+1:ℕ):ZMod r) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    rintro ⟨a,e⟩
    have : a < 2 := by
      by_contra! lo
      have := Nat.mul_le_mul_left r lo
      omega
    interval_cases a <;> simp at e
    omega
  have h : (((2*k+1:ℕ):ZMod r)^((r-1)/2))^2=1^2 := by
    rw [←pow_mul,one_pow,show (r-1)/2*2=r-1 by obtain ⟨b,e⟩ := ro;omega,
      ZMod.pow_card_sub_one_eq_one nz]
  have ko : Odd (2*k+1) := ⟨k,rfl⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with pos|neg
  · exact Or.inl (reach ro ord ko pos odd)
  · exact Or.inr (reach ro ord (uo.mul ko)
      (by rw [Nat.cast_mul,mul_pow,switch,neg,neg_one_mul,neg_neg]) odd)

theorem inverse (half : Odd ((r-1)/2)) :
    Odd (2*r-1) ∧ ((2*r-1:ℕ):ZMod r)^((r-1)/2)= -1 := by
  have := hr.out.one_lt
  refine ⟨⟨r-1,by omega⟩,?_⟩
  rw [Nat.cast_sub (by omega : 1≤2*r),Nat.cast_mul,ZMod.natCast_self,mul_zero,
    zero_sub,Nat.cast_one,half.neg_one_pow]

include ro ord in
theorem nonzero {K : Type*} [Field K] [CharP K q] : (r:K) ≠ 0 := by
  rw [Ne,CharP.cast_eq_zero_iff K q,Nat.prime_dvd_prime_iff_eq hq.out hr.out]
  intro eq
  subst q
  rw [ZMod.natCast_self,orderOf_zero] at ord
  obtain ⟨b,e⟩ := ro
  have := hr.out.one_lt
  omega

#print axioms exponent
#print axioms inverse
#print axioms nonzero

end
end Proofs.Beal.VariableOrbitSafeIndex
