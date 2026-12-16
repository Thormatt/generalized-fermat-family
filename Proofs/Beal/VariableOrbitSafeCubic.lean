module

public import Proofs.Beal.VariableOrbitSafeIntervals
import Mathlib.Tactic

/-! # The three exceptional signed rows at right exponent seven -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSafeCubic
open Finset VariableOrbitProgressionConvolution VariableOrbitSafeIntervals
open VariableOrbitSafeParity (eps signed signed_sum)
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

variable {p r : ℕ} [hp : Fact p.Prime] (safe : p=2*r+1) (ro : Odd r) (cls : p%7=6)
local notation "P" => ZMod p
local notation "F" => ZMod 7
local notation "U" => (ZMod p)ˣ

def transform (p : ℕ) [Fact p.Prime] (s : F) : F :=
  interval p 1 + s*interval p 2 + s^2*interval p 3

def determinant (p : ℕ) [Fact p.Prime] : ℤ :=
  interval p 1^3 + interval p 2^3 + interval p 3^3 -
    3*interval p 1*interval p 2*interval p 3

def flag (k j : ℕ) : F := if j < k then 1 else 0

def stencil (s : F) (j : ℕ) := flag 1 j + s*flag 2 j + s^2*flag 3 j

def pattern (s : F) (j : ℕ) := -2*(stencil s j-stencil s (6-j))

def mixed (t j : ℕ) : F := 2 * ∑ k ∈ Ico 1 (j+1), (k:F)^(7-1-t)

/-- The three discrete differences are the three Fourier rows. -/
theorem table (j : Fin 7) :
    2*(j.val:F)+1=pattern 1 j.val ∧
    mixed 2 j.val=pattern 2 j.val ∧ mixed 4 j.val=pattern 4 j.val := by
  revert j
  decide +kernel

include safe ro cls

theorem evaluate (f : R p 7) (s : F)
    (row : ∀ i : U, f.coeff i=pattern s ((i:P).val%7)) :
    signed r f= -4*transform p s := by
  have lt : 7 < p := by omega
  have h : (p:F)= -1 := by rw [←ZMod.natCast_mod p 7,cls]; decide
  have up (k : ℕ) :
      ∑ i : U, flag k ((i:P).val%7) * eps 7 r i=(interval p k:F) := by
    simpa only [flag,ite_mul,one_mul,zero_mul,interval] using reduction safe ro lt (by decide) h k
  have down (k : ℕ) :
      ∑ i : U, flag k (((-i:U):P).val%7) * eps 7 r i= -(interval p k:F) := by
    simpa only [flag,ite_mul,one_mul,zero_mul,interval] using reflected safe ro lt (by decide) h k
  have flip (i : U) : 6-((i:P).val%7) = ((-i:U):P).val%7 := by
    let _ : NeZero (i:P) := ⟨i.ne_zero⟩
    rw [Units.val_neg,ZMod.val_neg_of_ne_zero (i:P)]
    have := (i:P).val_lt
    omega
  rw [signed_sum]
  simp only [row,pattern,flip,stencil,mul_assoc,sub_mul,add_mul,sum_add_distrib,
    sum_sub_distrib,←mul_sum,up,down,transform]
  ring

theorem first : signed r (A p 7)= -4*transform p 1 := by
  apply evaluate safe ro cls
  intro i
  simp only [A,coeff_pack]
  rw [←ZMod.natCast_mod (i:P).val 7]
  exact (table ⟨(i:P).val%7,Nat.mod_lt _ (by decide)⟩).1

theorem second : signed r (B p 7 2)= -4*transform p 2 := by
  apply evaluate safe ro cls
  intro i
  simp only [B,coeff_pack]
  exact (table ⟨(i:P).val%7,Nat.mod_lt _ (by decide)⟩).2.1

theorem fourth : signed r (B p 7 4)= -4*transform p 4 := by
  apply evaluate safe ro cls
  intro i
  simp only [B,coeff_pack]
  exact (table ⟨(i:P).val%7,Nat.mod_lt _ (by decide)⟩).2.2

omit safe ro cls in
theorem cubic (u v w : F) :
    -4*(u+1*v+1^2*w) * (-4*(u+2*v+2^2*w)) * (-4*(u+4*v+4^2*w)) =
      -(u^3+v^3+w^3-3*u*v*w) := by
  revert u v w
  decide +kernel

theorem product : signed r (A p 7)*signed r (B p 7 2)*signed r (B p 7 4) =
    -(determinant p:F) := by
  rw [first safe ro cls,second safe ro cls,fourth safe ro cls]
  simp only [transform,determinant,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow,
    Int.cast_ofNat,cubic]

theorem criterion :
    (signed r (A p 7)≠0 ∧ signed r (B p 7 2)≠0 ∧ signed r (B p 7 4)≠0) ↔
      ¬(7:ℤ) ∣ determinant p := by
  have e : -(determinant p:F)=0 ↔ (7:ℤ) ∣ determinant p := by
    simpa only [neg_eq_zero,Nat.cast_ofNat] using ZMod.intCast_zmod_eq_zero_iff_dvd (determinant p) 7
  rw [←e,←product safe ro cls]
  simp only [mul_eq_zero,not_or,and_assoc]

#print axioms first
#print axioms second
#print axioms fourth
#print axioms product
#print axioms criterion
end
end Proofs.Beal.VariableOrbitSafeCubic
