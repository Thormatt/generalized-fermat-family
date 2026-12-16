module

public import Proofs.Beal.VariableOrbitCompositeNatural
import Mathlib.Tactic

/-! # Split the lower CRT condition into two initial intervals and a constant -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProgressionCut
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

theorem carry (a b : Q) :
    (a-b).val+b.val = a.val + (if b.val ≤ a.val then 0 else q) := by
  split
  next h => rw [ZMod.val_sub h]; omega
  next h =>
    have nz : b-a≠0 := sub_ne_zero.mpr (fun e => h (e ▸ le_rfl))
    let _ : NeZero (b-a) := ⟨nz⟩
    rw [←neg_sub b a,ZMod.val_neg_of_ne_zero _,ZMod.val_sub (by omega)]
    have := b.val_lt
    omega

variable (h : p≠q) (cls : (p:ZMod q)= -1)
include cls

theorem rep (i : U) (b : V) :
    (pair h (i,b)).val.val = (i:P).val + p*((((i:P).val:Q)-(b:Q)).val) := by
  let x := (i:P).val
  let k := (x:Q)-(b:Q)
  have bound : x+p*k.val < p*q := by
    have hi : k.val+1≤q := k.val_lt
    have lo : x<p := (i:P).val_lt
    have m := Nat.mul_le_mul_left p hi
    rw [Nat.mul_add,Nat.mul_one] at m
    omega
  have e : (pair h (i,b):ZMod (p*q))=(x+p*k.val:ℕ) := by
    apply (crt h).injective
    rw [VariableOrbitCompositeProjection.val,(crt h).apply_symm_apply,map_natCast]
    apply Prod.ext
    · change (i:P)=(x+p*k.val:ℕ)
      rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero]
      exact (ZMod.natCast_zmod_val _).symm
    change (b:Q)=(x+p*k.val:ℕ)
    rw [Nat.cast_add,Nat.cast_mul,cls,ZMod.natCast_zmod_val,neg_one_mul]
    unfold k
    abel
  rw [e,ZMod.val_natCast,Nat.mod_eq_of_lt bound]

/-- The two indicators include the boundary. The last term is independent
of b and hence disappears against every nontrivial power in the projection. -/
theorem split (i : U) (b : V) (v : Q) :
    (if pair h (i,b) ∈ lower (pair h (1,-1)) then v else 0) =
      (if (b:Q).val ≤ (i:P).val%q then v else 0) +
      (if ((-b:V):Q).val ≤ (i:P).val%q then v else 0) -
      (if p*q ≤ 2*((i:P).val+p*((i:P).val%q)) then v else 0) := by
  have m : pair h (1,-1)*pair h (i,b)=pair h (i,-b) := by
    rw [←map_mul]
    congr 1
    exact Prod.ext (one_mul _) (neg_one_mul _)
  simp only [mem,m,rep h cls]
  have r := carry ((i:P).val:Q) (b:Q)
  have s := carry ((i:P).val:Q) ((-b:V):Q)
  have d : (b:Q).val + ((-b:V):Q).val = q := by
    let _ : NeZero (b:Q) := ⟨b.ne_zero⟩
    rw [Units.val_neg,ZMod.val_neg_of_ne_zero _,Nat.add_sub_of_le (b:Q).val_lt.le]
  rw [ZMod.val_natCast] at r s
  have bd := Nat.mul_le_mul_left p (show (i:P).val%q+1≤q from Nat.mod_lt _ hq.out.pos)
  rw [Nat.mul_add,Nat.mul_one] at bd
  have lt := (i:P).val_lt
  have pr := congrArg (p * ·) r
  have ps := congrArg (p * ·) s
  have pd := congrArg (p * ·) d
  simp only [Nat.mul_add,mul_ite,mul_zero] at pr ps pd
  have bound (x : Q) : p*x.val+p≤p*q := by
    simpa only [Nat.mul_add,Nat.mul_one] using
      Nat.mul_le_mul_left p (show x.val+1≤q from x.val_lt)
  have x := bound (((i:P).val:Q)-(b:Q))
  have y := bound (((i:P).val:Q)-((-b:V):Q))
  split_ifs at pr ps ⊢ <;> first | omega | abel

#print axioms carry
#print axioms rep
#print axioms split

end
end Proofs.Beal.VariableOrbitProgressionCut
