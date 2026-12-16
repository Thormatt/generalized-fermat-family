module

public import Proofs.Beal.VariableSplitWitt
import Mathlib.Tactic

/-! # All axis coordinates over the prime residue field

Writing A=(1+w)/(1-w), the transported odd moments are 2 A (A²)^j.
The resultant reads the first entry and the sum. The sum of
all coordinates vanishes by the geometric series identity.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayAxis
open VariableCusp (Branch axisTarget residue_two_ne)
open VariableWittDisk (value)
open VariableSplitSamples (transport)
open Finset
set_option maxHeartbeats 1300000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] {w : ZMod q}

def ray (w : ZMod q) := (1+w)/(1-w)
def delta (w : ZMod q) := 2-(w+w⁻¹)

omit hq in
theorem half (odd : Odd q) : 2*(q/2)+1=q := by obtain ⟨n,e⟩ := odd;omega

theorem two (odd : Odd q) : (2:ZMod q) ≠ 0 := residue_two_ne (half odd)

theorem nonzero (large : 2<p) (hw : IsPrimitiveRoot w p) : ray w ≠ 0 := by
  apply div_ne_zero _ (sub_ne_zero.mpr (hw.ne_one hp.out.one_lt).symm)
  intro h
  have e : w= -1 := eq_neg_of_add_eq_zero_right h
  have d := hw.dvd_of_pow_eq_one 2 (by rw [e,neg_one_sq])
  exact large.not_ge (Nat.le_of_dvd (by decide) d)

theorem difference (hw : IsPrimitiveRoot w p) : delta w ≠ 0 := by
  have n := hw.ne_zero hp.out.ne_zero
  have e : delta w = -(1-w)^2/w := by rw [delta];field_simp;ring
  rw [e]
  exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (sub_ne_zero.mpr
    (hw.ne_one hp.out.one_lt).symm))) n

theorem ratio (hw : IsPrimitiveRoot w p) : delta w*(ray w)^2 = delta w-4 := by
  have n := hw.ne_zero hp.out.ne_zero
  have d := sub_ne_zero.mpr (hw.ne_one hp.out.one_lt).symm
  rw [delta,ray]
  field_simp
  ring

theorem not_one (odd : Odd q) (hw : IsPrimitiveRoot w p) : (ray w)^2 ≠ 1 := by
  intro e
  have t := ratio hw
  rw [e,mul_one] at t
  have a : (2:ZMod q)^2=0 := by linear_combination t
  exact pow_ne_zero 2 (two odd) a

theorem square (odd : Odd q) (w : ZMod q) (p : ℕ) :
    value p q .axis w ^2 = delta w^2/4*ray w^2 := by
  change ((delta w)^((q-1)/2+1)/2*ray w)^2=_
  rw [mul_pow,div_pow,←pow_mul,
    show ((q-1)/2+1)*2=q+1 by have := half odd;omega,
    pow_succ (delta w) q,ZMod.pow_card,←sq,show (2:ZMod q)^2=4 by ring]

theorem displacement (odd : Odd q) (hw : IsPrimitiveRoot w p) :
    delta w - (-(value p q .axis w)^2)=delta w^2/4 := by
  rw [square odd]
  have h : (4:ZMod q)≠0 := by rw [show (4:ZMod q)=2^2 by ring]; exact pow_ne_zero _ (two odd)
  field_simp
  linear_combination (delta w) * ratio hw

theorem start (odd : Odd q) (hw : IsPrimitiveRoot w p) :
    value p q .axis w * ((delta w^2/4)^(q/2-1)/delta w^(q/2-1))=2*ray w := by
  have hg := half odd
  have pos := hq.out.two_le
  have d := difference hw
  have t := two odd
  have u : (4:ZMod q)^(q/2-1)*4=1 := by
    rw [←pow_succ,Nat.sub_add_cancel (show 1≤q/2 by omega),show (4:ZMod q)=2^2 by ring,
      ←pow_mul,show 2*(q/2)=q-1 by omega,ZMod.pow_card_sub_one_eq_one t]
  have eq : delta w^2/4/delta w = delta w/4 := by field_simp
  rw [←div_pow,eq,div_pow]
  change delta w^((q-1)/2+1)/2 * ray w * _=_
  calc
    _ = (delta w ^ ((q-1)/2+1+(q/2-1))) * ray w / (2*4^(q/2-1)) := by
      rw [pow_add];ring
    _ = _ := by
      rw [show (q-1)/2+1+(q/2-1)=q-1 by omega,ZMod.pow_card_sub_one_eq_one d,
        div_eq_iff (mul_ne_zero t (left_ne_zero_of_mul (u ▸ one_ne_zero)))]
      linear_combination -ray w * u

theorem formula (odd : Odd q) (hw : IsPrimitiveRoot w p) (j : ℕ) (hj : j<q/2) :
    transport (value p q .axis w) (axisTarget (q/2) (delta w) (-(value p q .axis w)^2)) j =
      2*ray w * (ray w^2)^j := by
  rw [transport,axisTarget,displacement odd hw,pow_succ,pow_mul,square odd,mul_pow,
    ←start odd hw]
  apply Eq.symm
  rw [show q/2-1=j+(q/2-j-1) by omega,pow_add]
  ring

theorem sum_zero (large : 2<p) (odd : Odd q) (hw : IsPrimitiveRoot w p) :
    ∑ j ∈ range (q/2), transport (value p q .axis w)
      (axisTarget (q/2) (delta w) (-(value p q .axis w)^2)) j = 0 := by
  rw [Finset.sum_congr rfl (fun j h => formula odd hw j (mem_range.mp h)),←Finset.mul_sum]
  have e := geom_sum_mul (ray w^2) (q/2)
  rw [←pow_mul,show 2*(q/2)=q-1 by have := half odd;omega,
    ZMod.pow_card_sub_one_eq_one (nonzero large hw),sub_self] at e
  rw [(mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr (not_one odd hw)),mul_zero]

#print axioms formula
#print axioms sum_zero
end Proofs.Beal.VariableOrbitRayAxis
