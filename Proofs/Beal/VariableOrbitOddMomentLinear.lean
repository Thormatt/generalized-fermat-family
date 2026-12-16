module

public import Proofs.Beal.VariableOrbitOddMomentLabel
public import Proofs.Beal.VariableOrbitOddMomentFold
import Mathlib.Tactic

/-! # Direct digit polynomials in the two special residue classes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentLinear
open Finset VariableOrbitOddMoment VariableOrbitOddMomentPower VariableOrbitOddMomentLabel
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {R : Type*} [Field R] [Algebra (ZMod q) R]
local notation "ι" => algebraMap (ZMod q) R
variable (lt : q<p) (d : ZMod q)

theorem zero_part (t : R) : part 0 d t = -(ι d)*t^q := by
  rw [part,map_zero,zero_mul,sub_zero,div_one,sum_Ico_succ_top hq.out.one_lt.le]
  have e : ∑ i ∈ Ico 1 q, ι (carry q 0 d i)*t^i = 0 := by
    apply sum_eq_zero
    intro i h
    simp [carry,(mem_Ico.mp h).2.ne,zero_pow (Nat.ne_of_gt (mem_Ico.mp h).1)]
  rw [e,zero_add,show carry q 0 d q= -d by simp [carry],map_neg]

def pair (p : ℕ) (d : ZMod q) (i : ℕ) : ZMod q :=
  (if i=p-q then d else 0)-(if i=q then d else 0)

include lt in
theorem zero_reads : Reads R p 0 d (pair p d) := by
  intro t ht
  have h : t^ (p-q)=t⁻¹^q := by
    have nz := pow_ne_zero q (ht.ne_zero hp.out.ne_zero)
    apply mul_right_cancel₀ nz
    rw [inv_pow,inv_mul_cancel₀ nz,←pow_add,Nat.sub_add_cancel lt.le,ht.pow_eq_one]
  have a : p-q ∈ Ico 1 p := mem_Ico.mpr ⟨by omega,Nat.sub_lt hp.out.pos hq.out.pos⟩
  have b : q ∈ Ico 1 p := mem_Ico.mpr ⟨hq.out.pos,lt⟩
  simp only [poly,pair,map_sub,apply_ite ι,map_zero,sub_mul,sum_sub_distrib,ite_mul,zero_mul,
    sum_ite_eq',a,b,ite_true,h,digit,zero_part]
  ring

include lt in
theorem p_ne : (p:ZMod q) ≠ 0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  exact (Nat.prime_dvd_prime_iff_eq hq.out hp.out).not.mpr lt.ne

include lt in
theorem zero_test (h : Test p (pair p d)) : d=0 := by
  have a : p-q ∈ Ico 1 p := mem_Ico.mpr ⟨by omega,Nat.sub_lt hp.out.pos hq.out.pos⟩
  have b : q ∈ Ico 1 p := mem_Ico.mpr ⟨hq.out.pos,lt⟩
  have e := h 1 (Nat.coprime_one_left _)
  simp only [moment,pair,one_mul,mul_sub,sum_sub_distrib,mul_ite,mul_zero,
    sum_ite_eq',a,b,ite_true,Nat.mod_eq_of_lt lt,
    Nat.mod_eq_of_lt (mem_Ico.mp a).2,Nat.cast_sub lt.le,
    ZMod.natCast_self,sub_zero,zero_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (p_ne lt)

def mid (d : ZMod q) (t : R) := ∑ i ∈ Ico 1 q, ι (carry q 1 d i)*t^i

theorem mid_inv {t : R} (nz : t≠0) :
    mid d t⁻¹*t^q= -mid d t := by
  rw [mid,mid,sum_mul,VariableOrbitOddMomentFold.reflect
    (fun i => ι (carry q 1 d i)*t^i) q,←sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  have u := mem_Ico.mp hi
  have e : carry q 1 d (q-i)= -carry q 1 d i := by
    rw [carry,carry,ite_eq_right (by omega : q-i≠q),ite_eq_right u.2.ne,one_pow,one_pow,
      Nat.cast_sub u.2.le,ZMod.natCast_self,zero_sub,div_neg_eq_neg_div]
  have v : (t⁻¹)^i*t^q=t^(q-i) := by
    rw [inv_pow,show t^q=t^i*t^(q-i) by rw [←pow_add,Nat.add_sub_of_le u.2.le],←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ nz),one_mul]
  rw [mul_assoc,v,e,map_neg,neg_mul,neg_neg]

theorem one_part (t : R) :
    part 1 d t=(mid d t - ι d*t^q)/(1-t^q) := by
  rw [part,map_one,one_mul,sum_Ico_succ_top hq.out.one_lt.le,mid,show carry q 1 d q= -d by simp [carry],map_neg,neg_mul,←sub_eq_add_neg]

theorem one_digit {t : R} (ht : IsPrimitiveRoot t p) :
    digit 1 d t = ι d * ((1+t^q)/(t^q-1)) := by
  have nz := ht.ne_zero hp.out.ne_zero
  have n := pow_ne_zero q nz
  rw [digit,one_part,one_part,←mul_div_mul_right (mid d t⁻¹ - ι d*t⁻¹^q)
    (1-t⁻¹^q) n,sub_mul,sub_mul,one_mul,mul_assoc,mid_inv d nz,inv_pow,
    inv_mul_cancel₀ n,mul_one,←neg_sub (t^q) 1,div_neg_eq_neg_div]
  ring

def line (p : ℕ) (d : ZMod q) (n : ℕ) : ZMod q := d * (2*n/p-1)

include lt in
theorem line_value {w : R} (hw : IsPrimitiveRoot w p) :
    poly p (line p d) w = ι d * ((1+w)/(w-1)) := by
  have hn : (p:R) ≠ 0 := by rw [←map_natCast ι,_root_.map_ne_zero]; exact p_ne lt
  have hl := linear hw
  simp only [poly,line,map_mul,map_sub,map_div₀,map_ofNat,map_natCast,map_one,mul_assoc,
    sub_mul,one_mul,div_mul_eq_mul_div,←mul_sum,sum_sub_distrib,←sum_div,
    constant hw]
  congr 1
  field_simp [hn,sub_ne_zero.mpr (hw.ne_one hp.out.one_lt)]
  linear_combination 2*hl

include lt in
theorem one_reads :
    Reads R p 1 d (move (ZMod.unitOfCoprime q
      ((Nat.coprime_primes hq.out hp.out).mpr lt.ne)) (line p d)) := by
  intro t ht
  rw [one_digit d ht,poly_move _ _ ht,ZMod.coe_unitOfCoprime,ZMod.val_natCast_of_lt lt]
  exact line_value lt d (ht.pow_of_coprime _ ((Nat.coprime_primes hq.out hp.out).mpr lt.ne))

#print axioms zero_reads
#print axioms zero_test
#print axioms one_reads

end
end Proofs.Beal.VariableOrbitOddMomentLinear
