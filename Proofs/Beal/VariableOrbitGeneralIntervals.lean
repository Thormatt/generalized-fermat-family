module

public import Proofs.Beal.VariableOrbitUniversalCut
public import Proofs.Beal.VariableOrbitSafeIntervals
import Mathlib.Tactic

/-! # The same Legendre windows for every conductor residue -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitGeneralIntervals
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitSafeParity (eps)
open VariableOrbitSafeIntervals (window symbol)
open VariableOrbitUniversalCut (label recover prime_ne)
variable {p q r : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "U" => (ZMod p)ˣ

def index (q : ℕ) [Fact q.Prime] (i : U) := (label p q (i:ZMod p).val).val

theorem bound (i : U) : index q i < q := ZMod.val_lt _

variable (ne : p≠q)
def u (ne : p≠q) : U := Units.mk0 (q:ZMod p) (prime_ne ne.symm)
def sign (r : ℕ) (ne : p≠q) : Q := eps q r (u ne)

theorem nz (r : ℕ) : sign r ne ≠ 0 := by
  unfold sign eps
  split <;> simp

include ne in
theorem bucket (a : ℕ) (ha : a<p) : (label p q (q*a%p)).val = q*a/p := by
  have eq := congrArg (fun i : ℕ => (i:Q)) (Nat.mod_add_div (q*a) p)
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul] at eq
  have low : q*a/p<q := (Nat.div_lt_iff_lt_mul hp.out.pos).mpr (Nat.mul_lt_mul_of_pos_left ha hq.out.pos)
  have e : label p q (q*a%p) = (q*a/p:ℕ) := by
    apply mul_left_cancel₀ (prime_ne ne)
    rw [recover ne]
    linear_combination -eq
  rw [e,ZMod.val_natCast_of_lt low]

theorem product (i : U) : index q (u ne*i)=q*(i:P).val/p := by
  rw [index,Units.val_mul,show (u ne:P)=(q:P) from rfl,←ZMod.natCast_zmod_val (i:P),
    ←Nat.cast_mul,ZMod.val_natCast,bucket ne _ (i:P).val_lt,ZMod.val_natCast,
    Nat.mod_eq_of_lt (i:P).val_lt]

variable (safe : p=2*r+1) (ro : Odd r)
include safe

theorem reduction (k : ℕ) :
    (∑ i : U, if index q i < k then eps q r i else 0) =
    sign r ne * (window q p k:Q) := by
  unfold window
  rw [Int.cast_sum,mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft (u ne)) _ _ fun i => ?_
  change _ = if index q (u ne*i) < k then eps q r (u ne*i) else 0
  rw [product ne,VariableOrbitSafeParity.mul safe,symbol safe i,Int.cast_ite,Int.cast_zero,
    mul_ite_zero,sign]
  simp only [Nat.div_lt_iff_lt_mul hp.out.pos]

include ro

theorem reflected (k : ℕ) :
    (∑ i : U, if index q (-i) < k then eps q r i else 0) =
    -(sign r ne * (window q p k:Q)) := by
  have neg (i : U) : eps q r (-i) = -eps q r i := by
    rw [←neg_one_mul i,VariableOrbitSafeParity.mul safe]
    have minus : eps q r (-1:U)= -1 := by
      rw [eps,ro.neg_one_pow,ite_eq_right (Ne.symm (VariableOrbitSafeParity.neg safe))]
    rw [minus,neg_one_mul]
  rw [←reduction ne safe k,←sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.neg U) _ _ fun i => ?_
  simp only [Equiv.neg_apply,neg,neg_ite,neg_neg,neg_zero]

#print axioms bucket
#print axioms product
#print axioms reduction
#print axioms reflected

end
end Proofs.Beal.VariableOrbitGeneralIntervals
