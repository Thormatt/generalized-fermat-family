module

public import Proofs.Beal.VariableOrbitProgressionCut
import Mathlib.Tactic

/-! # Two interval formula for mixed CRT indicators without an ordering or reciprocal residue hypothesis -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitUniversalCut
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitCompositeProjection (pair crt row)
open VariableOrbitCompositeMixed (lower mem)
variable {p q t : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "U" => (ZMod p)ˣ
local notation "V" => (ZMod q)ˣ

open VariableOrbitProgressionCut (carry)

def label (p q i : ℕ) [Fact q.Prime] : ZMod q := -(p:ZMod q)⁻¹*i

variable (h : p≠q)

include h in
theorem prime_ne : (p:Q)≠0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr
  (fun d => h ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp d).symm)

def scale (h : p≠q) : V := Units.mk0 (-(p:Q)) (neg_ne_zero.mpr (prime_ne h))

include h in
theorem recover (x : ℕ) : (p:Q)*label p q x= -(x:Q) := by
  rw [label,←mul_assoc,mul_neg,mul_inv_cancel₀ (prime_ne h),neg_one_mul]

theorem rep (i : U) (b : V) :
    (pair h (i,scale h*b)).val.val = (i:P).val + p*((label p q (i:P).val-(b:Q)).val) := by
  let x := (i:P).val
  let k := label p q x-(b:Q)
  have bound : x+p*k.val < p*q := by
    have hi : k.val+1≤q := k.val_lt
    have lo : x<p := (i:P).val_lt
    have m := Nat.mul_le_mul_left p hi
    rw [Nat.mul_add,Nat.mul_one] at m
    omega
  have e : (pair h (i,scale h*b):ZMod (p*q))=(x+p*k.val:ℕ) := by
    apply (crt h).injective
    rw [VariableOrbitCompositeProjection.val,(crt h).apply_symm_apply,map_natCast]
    apply Prod.ext
    · change (i:P)=(x+p*k.val:ℕ)
      rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero]
      exact (ZMod.natCast_zmod_val _).symm
    change -(p:Q)*(b:Q)=(x+p*k.val:ℕ)
    rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
    unfold k
    rw [mul_sub,recover h]
    ring
  rw [e,ZMod.val_natCast,Nat.mod_eq_of_lt bound]

/-- The two indicators include the boundary. The last term is independent
of b and hence disappears against every nontrivial power in the projection. -/
theorem split (i : U) (b : V) (v : Q) :
    (if pair h (i,scale h*b) ∈ lower (pair h (1,-1)) then v else 0) =
      (if (b:Q).val ≤ (label p q (i:P).val).val then v else 0) +
      (if ((-b:V):Q).val ≤ (label p q (i:P).val).val then v else 0) -
      (if p*q ≤ 2*((i:P).val+p*((label p q (i:P).val).val)) then v else 0) := by
  have m : pair h (1,-1)*pair h (i,scale h*b)=pair h (i,scale h*(-b)) := by
    rw [←map_mul]
    congr 1
    exact Prod.ext (one_mul _) ((neg_one_mul _).trans (mul_neg _ _).symm)
  simp only [mem,m,rep h]
  have r := carry (label p q (i:P).val) (b:Q)
  have s := carry (label p q (i:P).val) ((-b:V):Q)
  have d : (b:Q).val + ((-b:V):Q).val = q := by
    let _ : NeZero (b:Q) := ⟨b.ne_zero⟩
    rw [Units.val_neg,ZMod.val_neg_of_ne_zero _,Nat.add_sub_of_le (b:Q).val_lt.le]
  have bd := Nat.mul_le_mul_left p (show (label p q (i:P).val).val+1≤q from (label p q (i:P).val).val_lt)
  rw [Nat.mul_add,Nat.mul_one] at bd
  have lt := (i:P).val_lt
  have pr := congrArg (p * ·) r
  have ps := congrArg (p * ·) s
  have pd := congrArg (p * ·) d
  simp only [Nat.mul_add,mul_ite,mul_zero] at pr ps pd
  have bound (x : Q) : p*x.val+p≤p*q := by
    simpa only [Nat.mul_add,Nat.mul_one] using
      Nat.mul_le_mul_left p (show x.val+1≤q from x.val_lt)
  have x := bound (label p q (i:P).val-(b:Q))
  have y := bound (label p q (i:P).val-((-b:V):Q))
  split_ifs at pr ps ⊢ <;> first | omega | abel

#print axioms recover
#print axioms rep
#print axioms split

end
end Proofs.Beal.VariableOrbitUniversalCut
