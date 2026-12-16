module

public import Proofs.Beal.VariableOrbitSweepSlopeNat
import Mathlib.Tactic

/-! # Sparse progression sums in the slope checker

Evaluate the low progression i + p ℕ and the high progression i−q + p ℕ
separately. Each requires at most 1 + q/p terms.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSweepSlopeSparse
open Finset VariableCrossBuckets VariableOrbitSweepSlopeNat
set_option maxHeartbeats 1350000

def collect (p q i : ℕ) (f : ℕ → ℕ) :=
  sumRange (fun n => if i+p*n≤q then f (i+p*n) else 0) (q/p+1)

def start (p q i : ℕ) := (i+p-q%p)%p

def folded (p q t i : ℕ) :=
  (collect p q i (low q t) + collect p q (start p q i) (high q t)) % (q^2)

def candidate (p q a : ℕ) := sub q a (folded p q a 0)

noncomputable section
variable {p q i : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "R" => ZMod (q^2)

omit hq in
theorem progression (lt : i<p) (f : ℕ → ℕ) (q : ℕ) :
    collect p q i f = ∑ k ∈ range (q+1), if k%p=i then f k else 0 := by
  rw [collect,VariableOrbitSweepSlopeLift.range_eq,←sum_filter,←sum_filter]
  apply sum_bij (fun n _ => i+p*n)
  · intro n hn
    obtain ⟨_,l⟩ := mem_filter.mp hn
    rw [mem_filter,mem_range,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]
    exact ⟨by omega,rfl⟩
  · intro n _ m _ h
    exact Nat.eq_of_mul_eq_mul_left hp.out.pos (Nat.add_left_cancel h)
  · intro k hk
    obtain ⟨m,e⟩ := mem_filter.mp hk
    have l := Nat.le_of_lt_succ (mem_range.mp m)
    have a := Nat.mod_add_div k p
    rw [e] at a
    refine ⟨k/p,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right l)),?_⟩,a⟩
    rwa [a]
  · intro n _
    rfl

omit hq in
theorem residue (q k : ℕ) (lt : i<p) : (k+q)%p=i ↔ k%p=start p q i := by
  have e (x y : ℕ) : x%p=y%p ↔ (x:ZMod p)=(y:ZMod p) :=
    (ZMod.natCast_eq_natCast_iff x y p).symm
  calc
    (k+q)%p=i ↔ (k+q)%p=i%p := by rw [Nat.mod_eq_of_lt lt]
    _ ↔ k%p=start p q i := by
      rw [start,e,e,Nat.cast_add,Nat.cast_sub (by have := Nat.mod_lt q hp.out.pos;omega),
        Nat.cast_add,ZMod.natCast_self,add_zero,ZMod.natCast_mod,eq_sub_iff_add_eq]

theorem body (t : ℕ) (lt : i<p) : (folded p q t i:R)=bucket p q t i := by
  have st : start p q i<p := Nat.mod_lt _ hp.out.pos
  rw [folded,ZMod.natCast_mod,progression lt,progression st,Nat.cast_add,
    Nat.cast_sum,Nat.cast_sum,←sum_add_distrib,bucket,VariableOrbitSweepSlopeLift.range_eq]
  apply sum_congr rfl
  intro k hk
  have b := Nat.le_of_lt_succ (mem_range.mp hk)
  simp only [Nat.cast_ite,Nat.cast_zero,low_cast t b,high_cast t b,residue q k lt]

theorem value (a : ℕ) : (candidate p q a:R)=(a:R)-bucket p q a 0 := by
  rw [candidate,sub_cast,body a hp.out.pos]

#print axioms progression
#print axioms body
#print axioms value

end
end Proofs.Beal.VariableOrbitSweepSlopeSparse
