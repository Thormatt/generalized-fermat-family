module

public import Proofs.Beal.VariableOrbitSafeParity
public import Proofs.Beal.VariableOrbitPrimeSigns
import Mathlib.Tactic

/-! # From the small residue buckets to partial Legendre sums -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSafeIntervals
open Finset
open VariableOrbitSafeParity (eps)
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600

variable {p q r : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "U" => (ZMod p)ˣ

def window (q p : ℕ) [Fact p.Prime] (k : ℕ) : ℤ :=
  ∑ i : (ZMod p)ˣ, if q*(i:ZMod p).val < k*p then legendreSym p (i:ZMod p).val else 0

def interval (p : ℕ) [Fact p.Prime] (k : ℕ) : ℤ := window 7 p k

/-- The unique representative of a in 1,…,p−1 is used for the symbol. -/
theorem symbol (safe : p=2*r+1) (i : U) :
    eps q r i = (legendreSym p (i:P).val:Q) := by
  have nz : ((i:P).val:P)≠0 := by rw [ZMod.natCast_zmod_val]; exact i.ne_zero
  have e : legendreSym p (i:P).val=1 ↔ i^r=1 := by
    rw [legendreSym.eq_one_iff' p nz,ZMod.euler_criterion _ nz,ZMod.natCast_zmod_val,
      show p/2=r by omega,←Units.val_pow_eq_pow_val,←Units.val_one (α:=P),Units.val_inj]
  by_cases h : i^r=1
  · rw [eps,ite_eq_left h,e.mpr h,Int.cast_one]
  have ne : (((i:P).val:ℤ):P)≠0 := by rw [Int.cast_natCast]; exact nz
  rw [eps,ite_eq_right h,(legendreSym.eq_neg_one_iff_not_one p ne).mpr
    (fun eq => h (e.mp eq)),Int.cast_neg,Int.cast_one]

/-- The target residue of the product qa modulo p records the interval
number of a whenever p ≡ −1 modulo q. -/
theorem bucket (cls : (p:Q)= -1) (a : ℕ) (ha : a < p) :
    (q*a%p)%q=q*a/p := by
  have eq := congrArg (fun i : ℕ => (i:Q)) (Nat.mod_add_div (q*a) p)
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,cls,neg_one_mul,
    ←sub_eq_add_neg,sub_eq_zero] at eq
  have low : q*a/p < q := (Nat.div_lt_iff_lt_mul hp.out.pos).mpr (Nat.mul_lt_mul_of_pos_left ha hq.out.pos)
  exact Eq.trans ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq) (Nat.mod_eq_of_lt low)

theorem reduction (safe : p=2*r+1) (ro : Odd r) (lt : q < p) (hl : 2 < q)
    (cls : (p:Q)= -1) (k : ℕ) :
    (∑ i : U, if (i:P).val%q < k then eps q r i else 0) = (window q p k:Q) := by
  have nz : (q:P) ≠ 0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr
    (Nat.not_dvd_of_pos_of_lt hq.out.pos lt)
  let u : U := Units.mk0 _ nz
  have hv : (u:P).val=q := ZMod.val_natCast_of_lt lt
  have h4 : p%4=3 := by obtain ⟨t,ht⟩ := ro; omega
  have hu : eps q r u=1 := by
    rw [symbol safe,hv,VariableOrbitPrimeSigns.flip h4 hl.ne',legendreSym,Int.cast_neg,
      Int.cast_natCast,cls,neg_neg,map_one,Int.cast_one]
  unfold window
  rw [Int.cast_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun i => ?_
  change _ = if ((u*i:U):P).val%q < k then eps q r (u*i) else 0
  rw [Units.val_mul,ZMod.val_mul,hv,bucket cls _ (i:P).val_lt,
    VariableOrbitSafeParity.mul safe,hu,one_mul,symbol safe,Int.cast_ite,Int.cast_zero]
  simp only [Nat.div_lt_iff_lt_mul hp.out.pos]

theorem reflected (safe : p=2*r+1) (ro : Odd r) (lt : q < p) (hl : 2 < q)
    (cls : (p:Q)= -1) (k : ℕ) :
    (∑ i : U, if ((-i:U):P).val%q < k then eps q r i else 0) = -(window q p k:Q) := by
  have ne (i : U) : eps q r (-i) = -eps q r i := by
    rw [←neg_one_mul i,VariableOrbitSafeParity.mul safe]
    have minus : eps q r (-1:U)= -1 := by
      rw [eps,ro.neg_one_pow,ite_eq_right (Ne.symm (VariableOrbitSafeParity.neg safe))]
    rw [minus,neg_one_mul]
  rw [←reduction safe ro lt hl cls k,←sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.neg U) _ _ fun i => ?_
  simp only [Equiv.neg_apply,ne,neg_ite,neg_neg,neg_zero]

#print axioms symbol
#print axioms bucket
#print axioms reduction
#print axioms reflected
end
end Proofs.Beal.VariableOrbitSafeIntervals
