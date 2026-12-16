module

public import Proofs.Beal.VariableOrbitOddMomentPrimary
import Mathlib.Tactic

/-! # The slope −1 has a geometric digit after relabeling -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentTerminal
open Finset VariableOrbitOddMoment VariableOrbitOddMomentLinear
open VariableOrbitOddMomentLabel VariableOrbitOddMomentPrimary
noncomputable section
set_option maxHeartbeats 1050000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {R : Type*} [Field R] [Algebra (ZMod q) R]
    (d : ZMod q)
local notation "ι" => algebraMap (ZMod q) R

theorem reflect_part (oq : Odd q) (t : R) :
    part (-1) d t = part 1 (-d) (-t) := by
  rw [part,part,map_neg,map_one,oq.neg_pow,one_mul,neg_one_mul]
  congr 1
  apply sum_congr rfl
  intro i hi
  by_cases e : i=q
  · subst i
    simp [carry,oq.neg_pow]
  · rw [carry,carry,ite_eq_right e,ite_eq_right e]
    simp only [map_div₀,map_neg,map_pow,map_one,one_pow,show -t=(-1:R)*t by ring, mul_pow]
    ring

theorem trivial {x : R} (nz : x≠0) :
    digit 1 d x = ι d * ((1+x^q)/(x^q-1)) := by
  have n := pow_ne_zero q nz
  rw [digit,one_part,one_part,←mul_div_mul_right (mid d x⁻¹ - ι d*x⁻¹^q)
    (1-x⁻¹^q) n,sub_mul,sub_mul,one_mul,mul_assoc,mid_inv d nz,inv_pow,
    inv_mul_cancel₀ n,mul_one,←neg_sub (x^q) 1,div_neg_eq_neg_div]
  ring

theorem terminal (oq : Odd q) {t : R} (nz : t≠0) :
    digit (-1) d t = ι d*((1-t^q)/(1+t^q)) := by
  rw [digit,reflect_part d oq,reflect_part d oq,←inv_neg,←digit,
    trivial (-d) (neg_ne_zero.mpr nz),oq.neg_pow,map_neg,
    show -t^q-1= -(1+t^q) by ring,div_neg_eq_neg_div,neg_mul_neg,sub_eq_add_neg]

theorem geom (hl : 2<q) (op : Odd p) {w : R} (hw : IsPrimitiveRoot w p) :
    poly p (alt d) w = ι d*((1-w)/(1+w)) := by
  have z : (2:R)≠0 := by
    have c : (2:ZMod q)≠0 := by
      rw [←Nat.cast_ofNat,Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) hl
    simpa only [map_ofNat] using ((_root_.map_ne_zero ι).mpr c)
  have n : 1+w≠0 := by
    intro h
    have e : w= -1 := eq_neg_of_add_eq_zero_right h
    have f := hw.pow_eq_one
    rw [e,op.neg_one_pow] at f
    exact z (by linear_combination -f)
  have h := geom_sum_mul (-w) p
  rw [op.neg_pow,hw.pow_eq_one,show range p=Ico 0 p from by ext; simp,
    ←sum_Ico_consecutive _ (by decide : 0≤1) hp.out.one_lt.le] at h
  simp only [poly,alt,map_mul,map_pow,map_neg,map_one,mul_assoc,←mul_pow,neg_one_mul,
    ←mul_sum]
  congr 1
  apply (eq_div_iff n).mpr
  simp at h
  linear_combination -h

theorem reads (lt : q<p) (hl : 2<q) :
    Reads R p (-1) d (move (ZMod.unitOfCoprime q
      ((Nat.coprime_primes hq.out hp.out).mpr lt.ne)) (alt d)) := by
  intro t ht
  have cp := (Nat.coprime_primes hq.out hp.out).mpr lt.ne
  rw [poly_move _ _ ht,ZMod.coe_unitOfCoprime,ZMod.val_natCast_of_lt lt,
    geom d hl (hp.out.odd_of_ne_two (by omega)) (ht.pow_of_coprime _ cp),
    terminal d (hq.out.odd_of_ne_two (by omega)) (ht.ne_zero hp.out.ne_zero)]

#print axioms reads

end
end Proofs.Beal.VariableOrbitOddMomentTerminal
