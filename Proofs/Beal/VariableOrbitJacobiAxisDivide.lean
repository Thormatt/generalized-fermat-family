module

public import Proofs.Beal.VariableOrbitJacobiAxisBound
import Mathlib.Tactic

/-! # Removing the conductor factor and bounding the exceptional primes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiAxisDivide
open Finset
open VariableOrbitJacobiAxisNumerator (term numerator piece)
open VariableOrbitJacobiAxisBound (short bound)
open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitRayTraceProfile (Axis)
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800

variable {p q d : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] {L : ℕ → ℕ}
    {a : ZMod p}
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "U" => (ZMod p)ˣ

theorem scaled (ord : orderOf a=d) (long : 1<d) (y : P) : (p:ℤ) ∣ numerator d a y := by
  have per := IsPrimitiveRoot.iff_orderOf.mpr ord
  have non := per.ne_one long
  have sum : ∑ j ∈ range d, a⁻¹^j=0 :=
    (mul_eq_zero.mp ((mul_geom_sum a⁻¹ d).trans (sub_eq_zero.mpr
      (by rw [inv_pow,per.pow_eq_one,inv_one])))).resolve_left (sub_ne_zero.mpr (inv_ne_one.mpr non))
  have e (x : P) : (term a.val x:P)=(a.val:P)^2*(-x-x) := by
    simp [term]
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [numerator,Int.cast_sum,e,←mul_sum,sum_sub_distrib,sum_neg_distrib,
    div_eq_mul_inv,←inv_pow,sum,mul_zero,neg_zero,sub_self]

theorem exception (ne : p≠q) (odd : Odd q) (ord : orderOf a=d) (long : 1<d) (cls : (q:P)=a)
    (test : Certificate q (-1:U) L) (no : ¬Axis p q d)
    {y : P} (nz : numerator d a y≠0) : q≤d*short a^2 := by
  have cp := (Nat.coprime_primes hp.out hq.out).mpr ne
  have dvd := cp.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp (scaled ord long y))
    (VariableOrbitJacobiAxisFixed.divides ne odd ord cls test no y)
  exact Nat.le_of_mul_le_mul_left
    ((Nat.le_of_dvd (Int.natAbs_pos.mpr nz) dvd).trans (bound d a y)) hp.out.pos

theorem outside (ne : p≠q) (odd : Odd q) (ord : orderOf a=d) (long : 1<d) (cls : (q:P)=a)
    (test : Certificate q (-1:U) L) (large : d*short a^2<q)
    {y : P} (nz : numerator d a y≠0) : Axis p q d := by
  by_contra no
  exact (not_le.mpr large) (exception ne odd ord long cls test no nz)

theorem first (large : 2<p) : numerator 1 (1:P) 1=(p:ℤ)-2 := by
  have h : 1-(p-1)=0 := by omega
  simp only [numerator,sum_range_one,pow_zero,div_one,term,piece,ZMod.val_neg_of_ne_zero (1:P),
    ZMod.val_one,h,Nat.sub_self,Nat.cast_zero,Nat.cast_one,Nat.cast_sub hp.out.one_le]
  ring

theorem split (large : 2<p) (odd : Odd q) (cls : (q:P)=1) (test : Certificate q (-1:U) L) :
    Axis p q 1 := by
  have lt : p<q := by
    have e := congrArg ZMod.val cls
    rw [ZMod.val_natCast,ZMod.val_one] at e
    rcases lt_trichotomy p q with h|h|h
    · exact h
    · rw [h,Nat.mod_self] at e
      contradiction
    · rw [Nat.mod_eq_of_lt h] at e
      exact (hq.out.ne_one e).elim
  rw [VariableOrbitJacobiAxisFixed.criterion lt.ne odd (by rw [cls,orderOf_one]) test]
  refine ⟨1,?_⟩
  rw [cls,first large,←Nat.cast_two (R:=ℤ),←Nat.cast_sub large.le,Int.natCast_dvd_natCast]
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

#print axioms scaled
#print axioms exception
#print axioms outside
#print axioms first
#print axioms split
end
end Proofs.Beal.VariableOrbitJacobiAxisDivide
