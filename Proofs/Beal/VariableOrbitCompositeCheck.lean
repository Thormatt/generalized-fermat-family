module

public import Proofs.Beal.VariableOrbitCompositeNatural
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic

/-! # Direct and cached verification of projected Jacobi certificates -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCompositeCheck
open Finset
open VariableOrbitCompositeCertificate (Certificate)
open VariableOrbitCompositeProjection (row)
open VariableOrbitCompositeNatural (value formula)
open VariableOrbitJacobiCheck (all one)
open VariableOrbitJacobiLinear (units_sum)
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6800

def accumulate (p : ℕ) (L R : ℕ → ℕ) (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => accumulate p L R j n + R (n+1)*L ((j*(n+1))%p)

def point (p q : ℕ) (L R : ℕ → ℕ) (j : ℕ) : Bool :=
  (accumulate p L R j (p-1) + (if j=p-1 then 1 else 0)) % q ==
    (if j=1 then 1 else 0) % q

def check (p q d t : ℕ) (L : ℕ → ℕ) : Bool :=
  all (point p q L (value p q d t)) (p-1)

def withRows (p q d t : ℕ) (L R : ℕ → ℕ) : Bool :=
  all (fun a => value p q d t a % q == R a % q) (p-1) &&
    all (point p q L R) (p-1)

variable {p q d t : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {L R : ℕ → ℕ} (h : p≠q)
local notation "P" => ZMod p
local notation "U" => (ZMod p)ˣ

theorem counts (L R : ℕ → ℕ) (j : U) :
    (∑ i : U, R (i:P).val * L ((j*i:U):P).val) = accumulate p L R (j:P).val (p-1) := by
  have e (n : ℕ) : accumulate p L R (j:P).val n =
      ∑ k ∈ range n, R (k+1)*L (((j:P).val*(k+1))%p) := by
    induction n with
    | zero => simp [accumulate]
    | succ n ih => rw [accumulate,ih,sum_range_succ]
  simp only [e,Units.val_mul,ZMod.val_mul]
  exact units_sum (p:=p) (fun k => R k * L (((j:P).val*k)%p))

theorem verified (matchRow : ∀ i : U, row h t i ≡ R (i:P).val [MOD q])
    (test : all (point p q L R) (p-1)) : Certificate h t L := by
  intro j
  have inj (i : U) : j=i ↔ (j:P).val=(i:P).val :=
    (Function.Injective.eq_iff (f:=fun a : U => (a:P).val)
      (fun _ _ e => Units.ext (ZMod.val_injective p e))).symm
  have e := one test (ZMod.val_pos.mpr (Units.ne_zero j))
    (Nat.le_sub_one_of_lt (j:P).val_lt)
  rw [point,beq_iff_eq] at e
  have eq : (∑ i : U, row h t i * L ((j*i:U):P).val) ≡
      ∑ i : U, R (i:P).val * L ((j*i:U):P).val [MOD q] :=
    Nat.ModEq.sum fun i _ => (matchRow i).mul_right _
  apply (eq.add_right _).trans
  simp only [counts,inj,Units.val_neg,Units.val_one,ZMod.val_neg_of_ne_zero (1:P),ZMod.val_one]
  exact e

theorem sound (hd : d*p%q=1) (ht : t≤q-1) (test : check p q d t L) : Certificate h t L :=
  verified h (R:=value p q d t) (fun i => by rw [formula h hd ht]) test

theorem cached (hd : d*p%q=1) (ht : t≤q-1) (test : withRows p q d t L R) :
    Certificate h t L := by
  rw [withRows,Bool.and_eq_true] at test
  refine verified h ?_ test.2
  intro i
  rw [formula h hd ht]
  have e := one test.1 (ZMod.val_pos.mpr (Units.ne_zero i))
    (Nat.le_sub_one_of_lt (i:P).val_lt)
  rw [beq_iff_eq] at e
  exact e

#print axioms counts
#print axioms verified
#print axioms sound
#print axioms cached
end
end Proofs.Beal.VariableOrbitCompositeCheck
