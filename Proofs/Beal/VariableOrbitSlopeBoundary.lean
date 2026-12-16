module

public import Proofs.Beal.VariableOrbitSlopeInterior
import Mathlib.Tactic

/-! # Antisymmetry and the three omitted columns -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSlopeBoundary
open Finset VariableCrossBuckets
open VariableOrbitSlopeTrace (active)
open VariableOrbitSweepSlopeLift (range_eq)
noncomputable section
set_option maxHeartbeats 1400000

variable {p q i j : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "R" => ZMod (q^2)
local notation "P" => ZMod p

omit hq in
theorem residues (li : i<p) (lj : j<p) (eq : (i:P)+j=2*q)
    (n m : ℕ) (sum : n+m=2*q) : n%p=i ↔ m%p=j := by
  have e : (n:P)+(m:P)=(i:P)+(j:P) := by rw [←Nat.cast_add,sum,Nat.cast_mul,Nat.cast_two,eq]
  have h (x y : ℕ) (lt : y<p) : x%p=y ↔ (x:P)=(y:P) := by
    rw [←(ZMod.val_injective p).eq_iff,ZMod.val_natCast,ZMod.val_natCast_of_lt lt]
  rw [h _ _ li,h _ _ lj]
  constructor
  · intro a; rw [a] at e;exact add_left_cancel e
  intro b; rw [b] at e;exact add_right_cancel e

omit hq in
theorem anti (t : R) (li : i<p) (lj : j<p) (eq : (i:P)+j=2*q) :
    bucket p q t i = -bucket p q t j := by
  rw [bucket,bucket,range_eq,range_eq]
  conv_rhs => rw [←sum_range_reflect]
  rw [←sum_neg_distrib]
  refine sum_congr rfl fun k hk => ?_
  have l := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have a := residues li lj eq k (q-k+q) (by omega)
  have b := residues li lj eq (k+q) (q-k) (by omega)
  rw [Nat.add_sub_cancel,Nat.choose_symm l,Nat.sub_sub_self l]
  simp only [a,b]
  split_ifs <;> ring

theorem middle (odd : Odd q) (t : R) : bucket p q t (q%p)=0 := by
  have l := Nat.mod_lt q hp.out.pos
  have e := anti t l l (by rw [ZMod.natCast_mod,two_mul])
  have unit : IsUnit (2:R) := by
    have d : ¬ q∣2 := Nat.not_dvd_of_pos_of_lt (by decide) (by
      have := hq.out.odd_iff.mp odd
      have := hq.out.two_le
      omega)
    exact_mod_cast (ZMod.isUnit_natCast_iff_not_dvd_pow hq.out (by decide : 0<2)).mpr d
  apply unit.mul_right_inj.mp
  rw [mul_zero,two_mul,←eq_neg_iff_add_eq_zero]
  exact e

theorem all (odd : Odd q) (t : R) (zero : bucket p q t 0=0)
    (inside : ∀ k ∈ active p q, bucket p q t k=0) : ∀ k<p, bucket p q t k=0 := by
  intro k lt
  by_cases f : k=0
  · exact f.symm ▸ zero
  by_cases g : q%p=k
  · exact g ▸ middle odd t
  by_cases h : (2*q)%p=k
  · rw [anti (j:=0) t lt hp.out.pos (by rw [←h,ZMod.natCast_mod,Nat.cast_zero,add_zero,
      Nat.cast_mul,Nat.cast_two]),zero,neg_zero]
  exact inside k (mem_filter.mpr ⟨mem_range.mpr lt,Nat.pos_of_ne_zero f,g,h⟩)

#print axioms anti
#print axioms middle
#print axioms all

end
end Proofs.Beal.VariableOrbitSlopeBoundary
