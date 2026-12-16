module

public import Proofs.Beal.VariableOrbitOddMoment
import Mathlib.Tactic

/-! # A periodic lift of the rational digit -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentFold
open Finset VariableOrbitOddMoment
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

theorem blocks {M : Type*} [AddCommMonoid M] (f : ℕ → M) (b n : ℕ) :
    ∑ i ∈ Ico 1 (n*b+1), f i =
    ∑ j ∈ range n, ∑ i ∈ Ico 1 (b+1), f (i+j*b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,←ih, Nat.succ_mul]
    simp only [sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    rw [sum_range_add]
    congr 1
    apply sum_congr rfl
    intro i _
    congr 1
    omega

theorem reflect {M : Type*} [AddCommMonoid M] (f : ℕ → M) (p : ℕ) :
    ∑ i ∈ Ico 1 p, f i = ∑ i ∈ Ico 1 p, f (p-i) := by
  apply sum_bij' (fun i _ => p-i) (fun i _ => p-i) <;>
    intro i hi <;> simp only [mem_Ico] at * <;> first | omega | congr 1; omega

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {l d : ZMod q} {R : Type*} [Field R] [Algebra (ZMod q) R]

local notation "ι" => algebraMap (ZMod q) R

def averaged (p : ℕ) (l : ZMod q) (f : ℕ → ZMod q) (n : ℕ) : ZMod q :=
  (∑ j ∈ range q, f (n+j*p)) / (1-l^p)

def folded (p : ℕ) (l : ZMod q) (f : ℕ → ZMod q) (n : ℕ) : ZMod q :=
  averaged p l f n - averaged p l f (p-n)

theorem lift_ne (lt : q<p) (hl : l ≠ 1) : l^p ≠ 1 := by
  intro h
  have h0 : l ≠ 0 := fun e => by rw [e,zero_pow hp.out.ne_zero] at h; exact zero_ne_one h
  have g := hp.out.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hq.out.one_lt) (by omega : q-1 < p))
  apply hl
  rw [←orderOf_eq_one_iff,←Nat.dvd_one,←g]
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h)
    (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h0))

theorem value (lt : q<p) (hl : l ≠ 1)
    (f : ℕ → ZMod q) (seq : ∀ i ∈ Ico 1 (q+1), ∀ j : ℕ, f (i+j*q)=carry q l d i*l^j)
    {t : R} (ht : IsPrimitiveRoot t p) :
    part l d t = ∑ i ∈ Ico 1 (p+1), ι (averaged p l f i)*t^i := by
  have v : (ι l*t^q)^p=ι (l^p) := by
    rw [mul_pow,pow_right_comm t q p,ht.pow_eq_one,one_pow,mul_one,map_pow]
  have n : 1 - ι (l^p) ≠ 0 := sub_ne_zero.mpr <| by
    rw [←map_one ι]
    exact fun h => lift_ne lt hl ((RingHom.injective ι) h.symm)
  have m : 1 - ι l*t^q ≠ 0 := by
    intro e
    apply n
    rw [←v,←sub_eq_zero.mp e,one_pow,sub_self]
  let B (i : ℕ) := ι (f i)*t^i
  have two : ∑ i ∈ Ico 1 (p*q+1), B i =
      (∑ i ∈ Ico 1 (q+1), ι (carry q l d i)*t^i) *
      ∑ j ∈ range p, (ι l*t^q)^j := by
    rw [blocks,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    unfold B
    rw [seq i hi j,map_mul,map_pow,pow_add,mul_pow,←pow_mul t q j,Nat.mul_comm j q]
    ring
  have one : ∑ i ∈ Ico 1 (p*q+1), B i =
      (∑ i ∈ Ico 1 (p+1), ι (averaged p l f i)*t^i) * (1-ι (l^p)) := by
    rw [Nat.mul_comm p q,blocks,sum_comm,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [averaged,map_div₀,map_sub,map_one,mul_right_comm,div_mul_cancel₀ _ n,map_sum,sum_mul]
    apply sum_congr rfl
    intro j _
    unfold B
    rw [pow_add,Nat.mul_comm j p,pow_mul,ht.pow_eq_one,one_pow,mul_one]
  rw [part,div_eq_iff m]
  apply mul_right_cancel₀ n
  have h := congrArg (fun a => a*(1-ι l*t^q)) (two.symm.trans one)
  simp only [mul_assoc,geom_sum_mul_neg,v] at h
  simpa only [mul_assoc,mul_left_comm,mul_comm] using h

theorem reads (lt : q<p) (hl : l ≠ 1)
    (f : ℕ → ZMod q) (seq : ∀ i ∈ Ico 1 (q+1), ∀ j : ℕ, f (i+j*q)=carry q l d i*l^j) :
    Reads R p l d (folded p l f) := by
  intro t ht
  rw [digit,value lt hl f seq ht,value lt hl f seq ht.inv,
    sum_Ico_succ_top hp.out.one_lt.le,sum_Ico_succ_top hp.out.one_lt.le,
    ht.pow_eq_one,ht.inv.pow_eq_one,add_sub_add_right_eq_sub,
    reflect (fun i => ι (averaged p l f i)*t⁻¹^i) p,←sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  have e : t⁻¹^(p-i)=t^i := by
    have nz := pow_ne_zero (p-i) (ht.ne_zero hp.out.ne_zero)
    apply mul_left_cancel₀ nz
    rw [inv_pow,mul_inv_cancel₀ nz,←pow_add,Nat.sub_add_cancel (mem_Ico.mp hi).2.le,
      ht.pow_eq_one]
  rw [folded,map_sub,sub_mul,e]

#print axioms blocks
#print axioms reflect
#print axioms reads

end
end Proofs.Beal.VariableOrbitOddMomentFold
