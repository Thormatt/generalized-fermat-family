module

public import Proofs.Beal.VariableOrbitSafePair
import Mathlib.Tactic

/-! # Consequences of a large spectral zero for a correlation row -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSafeCorrelation
open Finset VariableOrbitSafeSimple VariableOrbitSafePair
noncomputable section
set_option maxHeartbeats 1600000

variable {p q r u : ℕ} [hp : Fact p.Prime] [hr : Fact r.Prime] [hq : Fact q.Prime]
    (safe : p=2*r+1) (ro : Odd r) (ord : orderOf (q:ZMod r)=(r-1)/2) (odd : Odd q)
    (uo : Odd u) (switch : (u:ZMod r)^((r-1)/2)= -1)
local notation "U" => (ZMod p)ˣ

structure Thin (g : U → ZMod q) : Prop where
  square (k : U) : g k ^ 2 = g 1 ^ 2
  product (i j : U) : g (i*j) * g 1 = g i * g j

theorem Thin.powers {g : U → ZMod q} (h : Thin g)
    (x : U) (hx : g x=g 1) (n : ℕ) : g (x^n) = g 1 := by
  by_cases zero : g 1=0
  · simpa only [zero,zero_pow (by decide : 2≠0),sq_eq_zero_iff] using h.square (x^n)
  induction n with
  | zero => rw [pow_zero]
  | succ n ih =>
    rw [pow_succ]
    apply mul_right_cancel₀ zero
    rw [h.product,ih,hx]

variable {K : Type*} [Field K] [CharP K q] (χ : (ZMod p)ˣ →* K)
    (π : ZMod q →+* K) (f : (ZMod p)ˣ → ZMod q)
    (zero : ∑ i : (ZMod p)ˣ, π (f i)*χ i=0)
    (parity : ∀ i : (ZMod p)ˣ, π (f (-i)) = χ (-1) * π (f i))
    (big : ∃ i : (ZMod p)ˣ, χ i ^ 2 ≠ 1)

include safe ro ord odd uo switch zero parity big

theorem factor (i : U) :
    π (corr u f i)=π (corr u f 1) * χ i⁻¹ ^ r := by
  have compat (j : U) : π (corr u f (-j)) = χ (-1) * π (corr u f j) := by
    simp only [corr,map_sum,map_mul,neg_mul,parity,mul_sum]
    apply sum_congr rfl
    intro x _
    ring
  have a (j : U) := (VariableOrbitSafeFourier.invert safe χ π (corr u f) big compat j).symm.trans
    (isolate safe ro ord odd uo switch χ π f zero j)
  have b := a 1
  rw [inv_one,map_one,one_pow,mul_one] at b
  have nt : (2:K)≠0 := by
    rw [←map_ofNat π]
    exact (map_ne_zero π).mpr (VariableOrbitProgressionConvolution.two_ne odd)
  apply mul_left_cancel₀ (mul_ne_zero nt (VariableOrbitSafeIndex.nonzero (K:=K) ro ord))
  rw [a,←b,mul_assoc]

theorem thin : Thin (corr u f) := by
  have a := factor safe ro ord odd uo switch χ π f zero parity big
  constructor
  · intro i
    apply π.injective
    rw [map_pow,map_pow,a i,mul_pow,pow_right_comm (χ i⁻¹),
      VariableOrbitSafeFourier.period_sq safe χ,mul_one]
  · intro i j
    apply π.injective
    rw [map_mul,map_mul,a (i*j),a i,a j,mul_inv_rev,map_mul,mul_pow]
    ring

#print axioms Thin.powers
#print axioms thin

end
end Proofs.Beal.VariableOrbitSafeCorrelation
