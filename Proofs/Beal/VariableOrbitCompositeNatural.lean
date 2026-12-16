module

public import Proofs.Beal.VariableOrbitCompositeCertificate
public import Proofs.Beal.VariableOrbitJacobiLinear
import Mathlib.Tactic

/-! # A natural number evaluator for a projected mixed Jacobi row -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCompositeNatural
open Finset
open VariableOrbitCompositeProjection (crt pair row)
open VariableOrbitCompositeMixed (lower mem)
open VariableOrbitJacobiLinear (units_sum)
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6800

/-- d represents the inverse of p modulo q. -/
def lift (p q d a b : ℕ) : ℕ := a+p*((d*(q+b-a%q))%q)

def entry (p q d t a b : ℕ) : ℕ :=
  if lift p q d a b + lift p q d a (q-b)<p*q then b^(q-1-t)%q else 0

def accumulate (p q d t a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => accumulate p q d t a n + entry p q d t a (n+1)

def value (p q d t a : ℕ) : ℕ := accumulate p q d t a (q-1)

variable {p q d t : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (h : p≠q)
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "U" => (ZMod p)ˣ
local notation "V" => (ZMod q)ˣ

omit hp in
theorem bound {a : ℕ} (small : a<p) (d b : ℕ) : lift p q d a b<p*q := by
  have hi : (d*(q+b-a%q))%q+1≤q := Nat.mod_lt _ hq.out.pos
  have e := Nat.mul_le_mul_left p hi
  rw [Nat.mul_add,Nat.mul_one] at e
  unfold lift
  omega

omit hp in
theorem right (hd : d*p%q=1) (a b : ℕ) : (lift p q d a b:Q)=(b:Q) := by
  have inv : (p:Q)*(d:Q)=1 := by
    rw [mul_comm,←Nat.cast_mul]
    apply ZMod.val_injective q
    rw [ZMod.val_natCast,hd,ZMod.val_one]
  have lo : a%q≤q+b := (Nat.mod_lt _ hq.out.pos).le.trans (Nat.le_add_right _ _)
  rw [lift,Nat.cast_add,Nat.cast_mul,ZMod.natCast_mod,Nat.cast_mul,←mul_assoc,inv,one_mul,
    Nat.cast_sub lo,Nat.cast_add,ZMod.natCast_self,zero_add,ZMod.natCast_mod]
  abel

theorem read (hd : d*p%q=1) (u : U) (v : V) :
    (pair h (u,v)).val.val=lift p q d (u:P).val (v:Q).val := by
  have e : (pair h (u,v):ZMod (p*q))=(lift p q d (u:P).val (v:Q).val:ZMod (p*q)) := by
    apply (crt h).injective
    rw [VariableOrbitCompositeProjection.val,(crt h).apply_symm_apply,map_natCast]
    apply Prod.ext
    · change (u:P)=(lift p q d (u:P).val (v:Q).val:ℕ)
      rw [lift,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,
        ZMod.natCast_zmod_val]
    · change (v:Q)=(lift p q d (u:P).val (v:Q).val:ℕ)
      rw [right hd,ZMod.natCast_zmod_val]
  rw [e,ZMod.val_natCast,Nat.mod_eq_of_lt (bound (u:P).val_lt d (v:Q).val)]

omit hp in
theorem power (ht : t≤q-1) (v : V) :
    (((v⁻¹:V):Q)^t).val = (v:Q).val^(q-1-t)%q := by
  have e : ((v⁻¹:V):Q)^t=(v:Q)^(q-1-t) := by
    apply mul_right_cancel₀ (pow_ne_zero t v.ne_zero)
    rw [←pow_add,Nat.sub_add_cancel ht,ZMod.pow_card_sub_one_eq_one v.ne_zero,←mul_pow,
      show ((v⁻¹:V):Q)*(v:Q)=1 from v.inv_val,one_pow]
  rw [e,←ZMod.val_natCast q ((v:Q).val^(q-1-t)),Nat.cast_pow,ZMod.natCast_zmod_val]

theorem term (hd : d*p%q=1) (ht : t≤q-1) (u : U) (v : V) :
    (if pair h (u,v) ∈ lower (pair h (1,-1)) then (((v⁻¹:V):Q)^t).val else 0) =
      entry p q d t (u:P).val (v:Q).val := by
  have m : pair h (1,-1)*pair h (u,v)=pair h (u,-v) := by
    rw [←map_mul]
    congr 1
    exact Prod.ext (one_mul _) (neg_one_mul _)
  let _ : NeZero (v:Q) := ⟨v.ne_zero⟩
  simp only [mem,m,read h hd,Units.val_neg,ZMod.val_neg_of_ne_zero (v:Q),power ht,entry]

theorem formula (hd : d*p%q=1) (ht : t≤q-1) (u : U) :
    row h t u=value p q d t (u:P).val := by
  have eq (n : ℕ) : accumulate p q d t (u:P).val n =
      ∑ i ∈ range n, entry p q d t (u:P).val (i+1) := by
    induction n with
    | zero => simp [accumulate]
    | succ n ih => rw [accumulate,ih,sum_range_succ]
  simp only [row,term h hd ht,value,eq]
  exact units_sum (p:=q) (entry p q d t (u:P).val)

#print axioms read
#print axioms power
#print axioms term
#print axioms formula
end
end Proofs.Beal.VariableOrbitCompositeNatural
