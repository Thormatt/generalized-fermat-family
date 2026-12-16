module

public import Proofs.Beal.VariableOrbitJacobiHalf
import Mathlib.Tactic

/-! # A natural arithmetic verifier for translated Jacobi weights -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiCheck
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open NumberField VariableClassAction
open VariableOrbitRaySlopeCharacter (aut root)
variable {p q : ℕ} [hp : Fact p.Prime]
local notation "U" => (ZMod p)ˣ
open VariableOrbitJacobiInterface

def accumulate (p : ℕ) (L : ℕ → ℕ) (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => accumulate p L j n + L ((j*(n+1))%p)

def check (p q s : ℕ) (L : ℕ → ℕ) (j : ℕ) : Bool :=
  (accumulate p L j ((p-1)/2) + (if j=1 then 1 else 0)
    + (if j=p-s then 1 else 0))%q ==
    ((if j=s then 1 else 0) + (if j=p-1 then 1 else 0))%q

def all (test : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => test (n+1) && all test n

theorem one {test : ℕ → Bool} {n j : ℕ} (e : all test n) (lo : 0<j) (hi : j≤n) : test j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [all,Bool.and_eq_true] at e
    rcases hi.eq_or_lt with r|r
    · rw [r];exact e.1
    exact ih e.2 (by omega)

theorem counts (L : ℕ → ℕ) (j : U) :
    (∑ i ∈ half p, L ((j*i:U):ZMod p).val) =
      accumulate p L (j:ZMod p).val ((p-1)/2) := by
  have e (n : ℕ) : accumulate p L (j:ZMod p).val n =
      ∑ k ∈ range n, L (((j:ZMod p).val*(k+1))%p) := by
    induction n with
    | zero => simp [accumulate]
    | succ n ih => rw [accumulate,ih,sum_range_succ]
  simp only [e,Units.val_mul,ZMod.val_mul]
  exact VariableOrbitJacobiHalf.sum (p:=p) (fun k => L (((j:ZMod p).val*k)%p))

theorem sound (s : U) (L : ℕ → ℕ)
    (test : all (check p q (s:ZMod p).val L) (p-1)) :
    Certificate q s L := by
  intro j
  have inj (i : U) : j=i ↔ (j:ZMod p).val=(i:ZMod p).val :=
    (Function.Injective.eq_iff (f:=fun a : U => (a:ZMod p).val)
      (fun _ _ h => Units.ext (ZMod.val_injective p h))).symm
  have e := one test (ZMod.val_pos.mpr (Units.ne_zero j))
    (Nat.le_sub_one_of_lt (j:ZMod p).val_lt)
  rw [check,beq_iff_eq] at e
  let _ : NeZero (s:ZMod p) := ⟨Units.ne_zero s⟩
  simp only [counts,inj,Units.val_neg,Units.val_one,ZMod.val_neg_of_ne_zero (s:ZMod p),
    ZMod.val_neg_of_ne_zero (1:ZMod p),ZMod.val_one]
  exact e

#print axioms sound

end
end Proofs.Beal.VariableOrbitJacobiCheck
