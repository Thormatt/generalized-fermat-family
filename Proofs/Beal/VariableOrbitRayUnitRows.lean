module

public import Proofs.Beal.VariableOrbitRayUnitDual
public import Proofs.Beal.VariableOrbitJacobiCheck
import Mathlib.Tactic

/-! # A bounded natural-number verifier for the circular unit dual -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayUnitRows
open Finset VariableOrbitRayUnitDual
open VariableOrbitRayFourier (to_range)
open VariableOrbitJacobiCheck (all one)
noncomputable section

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "Q" => ZMod q
local notation "P" => ZMod p

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

def check (p q : ℕ) (v L : ℕ → ℕ) (c j : ℕ) : Bool :=
  (total (fun r => L r * v (r*j%p)) p + c) % q ==
    (if j=1 ∨ j=p-1 then 1 else 0)

def valid (p q : ℕ) (v L : ℕ → ℕ) (c : ℕ) : Bool :=
  L 0 == 0 && total L p % q == 0 && all (check p q v L c) (p-1)

def vec (p q : ℕ) (f : ℕ → ℕ) (x : ZMod p) : ZMod q := f x.val

theorem row_sum (f : ℕ → ℕ) : ∑ x : P, (f x.val : Q) = (total f p : Q) := by
  have h (n : ℕ) : ∑ k ∈ range n, f k = total f n := by
    induction n with
    | zero => simp [total]
    | succ n ih => rw [sum_range_succ,total,ih]
  rw [to_range (p:=p) (fun i => (f i:Q)),←Nat.cast_sum,h]

theorem sound (v L : ℕ → ℕ) (c : ℕ) (ok : valid p q v L c) :
    Dual (vec p q v) (vec p q L) (c:Q) := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨hz,hs⟩,ht⟩ := ok
  refine ⟨by rw [vec,ZMod.val_zero,hz,Nat.cast_zero],?_,?_⟩
  · unfold vec
    rw [row_sum]
    apply ZMod.val_injective q
    rw [ZMod.val_natCast,ZMod.val_zero,hs]
  intro j nj
  have row := one ht (ZMod.val_pos.mpr nj) (Nat.le_sub_one_of_lt j.val_lt)
  rw [check,beq_iff_eq] at row
  have a := row_sum (p:=p) (q:=q) (fun r => L r * v (r*j.val%p))
  simp only [Nat.cast_mul] at a
  simp only [vec,ZMod.val_mul,a,eq_sub_iff_add_eq,←Nat.cast_add]
  apply ZMod.val_injective q
  have inj (k : P) : j=k ↔ j.val=k.val := (ZMod.val_injective p).eq_iff.symm
  simp only [ZMod.val_natCast,inj,apply_ite ZMod.val,ZMod.val_neg_of_ne_zero (1:P),
    ZMod.val_one,ZMod.val_zero]
  exact row

#print axioms sound

end
end Proofs.Beal.VariableOrbitRayUnitRows
