module

public import Proofs.Beal.VariableOrbitRayShiftCriterion
import Mathlib.Tactic

/-! # Integer data for each infinity branch

The correction is a multiple of the ordinary Fermat quotient at p.
The coefficient multiplying it uses modular powering, including
the case when q divides p−1.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayShiftScalar
open VariableWitt VariableCusp VariableOrbitRayShiftDigit
open VariableOrbitRayShiftInfinity
set_option maxHeartbeats 1200000

def fermat (p q : ℕ) := (p^(q-1)-1)/q

def factor (p q : ℕ) (br : Branch) : ℤ :=
  match br with
  | .axis => 0
  | .unramified => ((p-1)^(q-2)%q:ℕ)
  | .ramified => -1

def scalar (p q : ℕ) (br : Branch) := -factor p q br * fermat p q

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (h : VariableAwayFields.Range p q) (odd : Odd q)

include h in
theorem fermat_spec : p^(q-1)=1+q*fermat p q := by
  have cop : p.Coprime q := (Nat.coprime_primes hp.out hq.out).mpr h.ne.symm
  have e := Nat.ModEq.pow_card_sub_one_eq_one hq.out cop
  have lt : 1≤p^(q-1) := one_le_pow₀ hp.out.one_le
  have dvd := (Nat.modEq_iff_dvd' lt).mp e.symm
  rw [fermat,Nat.mul_div_cancel' dvd,Nat.add_sub_of_le lt]

omit hp in
include odd in
theorem inverse (a : ZMod q) : a⁻¹ = a^(q-2) := by
  have gt : 2<q := by have := hq.out.two_le;obtain ⟨j,e⟩ := odd;omega
  by_cases e : a=0
  · rw [e,inv_zero,zero_pow (by omega : q-2≠0)]
  apply mul_left_cancel₀ e
  rw [mul_inv_cancel₀ e,←pow_succ',show q-2+1=q-1 by omega,
    ZMod.pow_card_sub_one_eq_one e]

omit hp in
include odd in
theorem factor_eq (br : Branch) : factor p q br =
    VariableOrbitRayShiftDouble.constant p q br := by
  cases br with
  | axis | ramified => rfl
  | unramified =>
    rw [factor,VariableOrbitRayShiftDouble.constant,VariableRealUnit.scale,inverse odd,
      ←Nat.cast_pow,ZMod.val_natCast]

variable {K : Type*} [Field K] [Finite K] [CharP K q]

include h in
theorem prime_digit : D (p:W q K) = -(fermat p q:K) := by
  have a : (p:W q K)^(q-1)=1+q*fermat p q := by
    exact_mod_cast fermat_spec h
  have e : delta (p:W q K)= -(p:W q K)*fermat p q := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq.out.ne_zero : (q:W q K) ≠ 0)
    rw [←spec,map_natCast,show (p:W q K)^q=(p:W q K)^(q-1)*p by
      rw [←pow_succ,Nat.sub_add_cancel hq.out.one_le],a]
    ring
  have nz : (p:K)≠0 := by
    rw [ne_eq,CharP.cast_eq_zero_iff K q,Nat.dvd_prime hp.out]
    exact not_or.mpr ⟨hq.out.ne_one,h.ne⟩
  have b : (p:K)^q=(p:K) := by rw [←frobenius_def,map_natCast]
  rw [D,e,map_mul,map_neg,map_natCast,map_natCast,b]
  field_simp

include h odd in
theorem scalar_eq (br : Branch) : (scalar p q br:K) = correction p q br := by
  rw [scalar,Int.cast_mul,Int.cast_neg,Int.cast_natCast,factor_eq odd,
    correction,prime_digit h]
  ring

#print axioms fermat_spec
#print axioms factor_eq
#print axioms prime_digit
#print axioms scalar_eq
end Proofs.Beal.VariableOrbitRayShiftScalar
