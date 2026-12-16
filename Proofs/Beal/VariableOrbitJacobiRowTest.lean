module

public import Proofs.Beal.VariableOrbitJacobiLinear
public import Proofs.Beal.VariableOrbitRayFourier
import Mathlib.Tactic

/-! # A Jacobi certificate detects odd residue rows and their first differences -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiRowTest
open Finset
open VariableOrbitJacobiLinear (Certificate combine)
open VariableOrbitRayFourier (residue)
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "U" => (ZMod p)ˣ

def row (f : U → Q) (b : U) : Q :=
  ∑ i : U, residue q (i:P)*f (b/i)

theorem two (odd : Odd q) : (2:Q)≠0 := by
  have big : 2<q := by
    obtain ⟨k,e⟩ := odd
    have := hq.out.two_le
    omega
  exact_mod_cast (show ((2:ℕ):Q)≠0 from (ZMod.natCast_eq_zero_iff _ _).not.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) big))

variable {s : (ZMod p)ˣ} {L : ℕ → ℕ} {f : (ZMod p)ˣ → ZMod q}

theorem fixed (odd : Odd q) (test : Certificate q s L) (neg : ∀ x, f (-x)= -f x)
    (zero : ∀ b, row f b=0) (x : U) : f (x*s)=f x := by
  let F : U → Multiplicative Q := fun i => Multiplicative.ofAdd (f (x*i))
  have kill (i : U) : F i^q=1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul,toAdd_one]
  have rel (b : U) : ∏ i : U, F (b*i⁻¹)^(i:P).val=1 := by
    apply Multiplicative.toAdd.injective
    simpa only [F,toAdd_prod,toAdd_pow,toAdd_ofAdd,nsmul_eq_mul,toAdd_one,row,
      residue,div_eq_mul_inv,mul_assoc] using zero (x*b)
  have e := combine F kill rel s test
  change f (x*1)+f (x*(-s))=f (x*s)+f (x*(-1)) at e
  rw [mul_one,mul_neg,mul_neg_one,neg,neg] at e
  apply mul_left_cancel₀ (two odd)
  linear_combination -e

theorem row_neg (neg : ∀ x, f (-x)= -f x) (b : U) : row f (-b)= -row f b := by
  simp only [row,neg_div,neg,mul_neg,sum_neg_distrib]

theorem second (odd : Odd q) (test : Certificate q s L) (neg : ∀ x, f (-x)= -f x)
    (symmetric : f s⁻¹=f s) (zero : ∀ b, row (row f) b=0) : f s=f 1 := by
  let u : U → Q := fun x => f (x*s)-f x
  have un (x : U) : u (-x)= -u x := by
    simp only [u,neg_mul,neg]
    ring
  have uz (b : U) : row u b=0 := by
    have e := fixed odd test (row_neg neg) zero b
    simp only [row,u,mul_sub,sum_sub_distrib,div_mul_eq_mul_div]
    exact sub_eq_zero.mpr e
  have e := fixed odd test un uz s⁻¹
  simp only [u,inv_mul_cancel,one_mul,symmetric] at e
  apply mul_left_cancel₀ (two odd)
  linear_combination e

#print axioms fixed
#print axioms row_neg
#print axioms second
end
end Proofs.Beal.VariableOrbitJacobiRowTest
