module

public import Proofs.Beal.VariableOrbitSafeField
import Mathlib.Tactic

/-! # The unique quadratic character and the two exceptional projections -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSafeParity
open Finset MonoidAlgebra VariableOrbitProgressionConvolution
open VariableOrbitSafeSimple VariableOrbitSafeField
noncomputable section
set_option maxHeartbeats 1500000

variable {p q r : ℕ} [hp : Fact p.Prime] [hr : Fact r.Prime] [hq : Fact q.Prime]
    (safe : p=2*r+1) (ro : Odd r) (ord : orderOf (q:ZMod r)=r-1) (odd : Odd q)
local notation "U" => (ZMod p)ˣ
local notation "F" => ZMod q

def signed (r : ℕ) (f : R p q) : F := ∑ i : U, if i^r=1 then f.coeff i else -f.coeff i

def eps (q r : ℕ) (i : U) : ZMod q := if i^r=1 then 1 else -1

omit hr in
theorem signed_sum (f : R p q) : signed r f = ∑ i : U, f.coeff i * eps q r i := by
  simp only [signed,eps,mul_ite,mul_one,mul_neg]

include safe

omit hr in
theorem neg : (1:U) ≠ -1 := by
  intro e
  have a := congrArg (fun i : U => (i:ZMod p)) e
  simp only [Units.val_one,Units.val_neg] at a
  have z : (2:ZMod p)=0 := by linear_combination a
  rw [←Nat.cast_two,ZMod.natCast_eq_zero_iff] at z
  have := hp.out.one_lt
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) z

omit hr in
theorem mul (i j : U) : eps q r (i*j) = eps q r i * eps q r j := by
  rw [eps,eps,eps,mul_pow]
  rcases sign safe i with e|e <;> rcases sign safe j with f|f <;>
    simp [e,f,Ne.symm (neg safe)]

omit hr in
theorem product (f g : R p q) : signed r (f*g) = signed r f * signed r g := by
  rw [signed_sum,signed_sum,signed_sum]
  simp_rw [convolution,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft i⁻¹)
  intro j
  change f.coeff i*g.coeff (i⁻¹*j)*eps q r j =
    f.coeff i*eps q r i*(g.coeff (i⁻¹*j)*eps q r (i⁻¹*j))
  rw [show eps q r j=eps q r i*eps q r (i⁻¹*j) by rw [←mul safe,mul_inv_cancel_left]]
  ring

include ro

omit hr in
theorem target : signed r (M p q)=2 := by
  rw [signed_sum]
  simp only [coeff_M,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,sum_ite_eq',
    mem_univ,ite_true,eps,one_pow,ro.neg_one_pow,ite_eq_right (Ne.symm (neg safe))]
  ring

variable {K : Type} [Field K] (φ : R p q →+* K)

omit hr in
theorem parity (small : ∀ i : U, χ φ i ^ 2 = 1) (i : U) :
    χ φ i = if i^r=1 then 1 else χ φ (-1) := by
  have e : χ φ i=χ φ (i^r) := by
    obtain ⟨b,eq⟩ := ro
    rw [map_pow,eq,pow_succ,pow_mul,small,one_pow,one_mul]
  rw [e]
  rcases sign safe i with a|a
  · rw [a,ite_eq_left rfl,map_one]
  · rw [ite_eq_right (by rw [a]; exact Ne.symm (neg safe) : i^r≠1),a]

include ord odd

theorem small (f : R p q) (zero : φ f=0)
    (symm : ∀ i : U, π φ (f.coeff (-i)) = χ φ (-1) * π φ (f.coeff i))
    (diff : ∃ i j, f.coeff i ^ 2 ≠ f.coeff j ^ 2) : ∀ i : U, χ φ i ^ 2=1 := by
  let _ := VariableOrbitSafeField.field φ
  by_contra! big
  obtain ⟨i,j,ne⟩ := diff
  rw [expansion] at zero
  exact ne (VariableOrbitSafeFourier.constant_squares safe ro ord odd (χ φ) (π φ)
    (fun x => f.coeff x) zero symm big i j)

#print axioms product
#print axioms target
#print axioms small

end
end Proofs.Beal.VariableOrbitSafeParity
