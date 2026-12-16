module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic

/-! # The finite Fourier transform of the odd residue function -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayFourier
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "P" => ZMod p
local notation "Q" => ZMod q

def residue (q : ℕ) (x : P) : ZMod q := x.val

def oddPart (q : ℕ) (x : P) : ZMod q := residue q x - residue q (-x)

def phase (w : Q) (x : P) := w^x.val

omit hp hq in
theorem to_range {R : Type*} [AddCommMonoid R] [NeZero p] (f : ℕ → R) :
    (∑ x : P, f x.val) = ∑ n ∈ range p, f n := by
  rw [←(ZMod.finEquiv p).toEquiv.sum_comp (fun x => f x.val),←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  congr 1
  cases p with
  | zero => exact Fin.elim0 i
  | succ n => rfl

theorem weighted (w : Q) (n : ℕ) :
    (w-1)*(∑ i ∈ range n, (i:Q)*w^i) =
      (n:Q)*w^n - w*∑ i ∈ range n, w^i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,mul_add,ih,Nat.cast_succ,pow_succ]
    ring

theorem add {w : Q} (hw : w^p=1) (x y : P) :
    phase w (x+y)=phase w x*phase w y := by
  rw [phase,phase,phase,ZMod.val_add,←pow_add]
  exact pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hw

theorem mul {w : Q} (hw : w^p=1) (x y : P) :
    phase w (x*y)=phase (phase w x) y := by
  rw [phase,phase,phase,ZMod.val_mul,←pow_mul]
  exact pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hw

theorem primitive {w : Q} (hw : IsPrimitiveRoot w p) {x : P} (nx : x≠0) :
    IsPrimitiveRoot (phase w x) p := by
  apply hw.pow_of_coprime
  exact (hp.out.coprime_iff_not_dvd.mpr
    (fun dv => (ZMod.val_ne_zero _).mpr nx (Nat.eq_zero_of_dvd_of_lt dv x.val_lt))).symm

theorem vanish {w : Q} (hw : IsPrimitiveRoot w p) :
    ∑ i ∈ range p, w^i = 0 := by
  apply (mul_eq_zero.mp ((mul_geom_sum w p).trans (sub_eq_zero.mpr hw.pow_eq_one))).resolve_left
  exact sub_ne_zero.mpr (hw.ne_one hp.out.one_lt)

theorem transform {w : Q} (hw : IsPrimitiveRoot w p) :
    ∑ x : P, residue q x * phase w x = (p:Q)/(w-1) := by
  rw [show (∑ x : P, residue q x * phase w x) = _ from
    to_range (p:=p) (fun i => (i:Q)*w^i)]
  apply (eq_div_iff (sub_ne_zero.mpr (hw.ne_one hp.out.one_lt))).mpr
  rw [mul_comm,weighted,hw.pow_eq_one,vanish hw,mul_one,mul_zero,sub_zero]

theorem odd_transform {w : Q} (hw : IsPrimitiveRoot w p) :
    ∑ x : P, oddPart q x * phase w x = -(p:Q)*((1+w)/(1-w)) := by
  simp only [oddPart,sub_mul,sum_sub_distrib]
  rw [transform hw,← Equiv.sum_comp (Equiv.neg P) (fun x => residue q (-x)*phase w x)]
  have rev (x : P) : phase w (-x)=phase (w⁻¹) x := by
    rw [show phase (w⁻¹) x=(w⁻¹)^x.val from rfl,inv_pow]
    exact eq_inv_of_mul_eq_one_left (by rw [←show phase w x=w^x.val from rfl,←add hw.pow_eq_one];simp [phase])
  simp only [Equiv.neg_apply,neg_neg,rev]
  rw [transform hw.inv]
  have ne := hw.ne_one hp.out.one_lt
  have nz := hw.ne_zero hp.out.ne_zero
  have no := sub_ne_zero.mpr ne
  have no' := sub_ne_zero.mpr ne.symm
  rw [inv_eq_one_div,div_sub_one nz,div_div_eq_mul_div]
  field_simp
  ring

#print axioms odd_transform

end
end Proofs.Beal.VariableOrbitRayFourier
