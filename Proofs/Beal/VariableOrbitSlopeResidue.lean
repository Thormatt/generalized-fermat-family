module

public import Proofs.Beal.VariableOrbitSlopeQuotient
public import Proofs.Beal.VariableOrbitSweepSlopeLift
import all Proofs.Beal.VariableSlope
import Mathlib.Tactic

/-! # Wrapped columns of the normalized cross polynomial -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSlopeResidue
open Finset VariableOrbitSlopeQuotient VariableCrossBuckets
noncomputable section
set_option maxHeartbeats 1250000

variable {p q i d : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "R" => ZMod (q^2)

omit hp in
theorem wrap (t : R) (pos : 0 < i) (middle : q%p≠i) (last : (2*q)%p≠i) :
    bucket p q t i =
      (q:R) * ∑ n ∈ range (2*q), if n%p=i then part q t n else 0 := by
  rw [two_mul] at last ⊢
  rw [bucket,VariableOrbitSweepSlopeLift.range_eq,sum_range_succ,
    ite_eq_right middle,ite_eq_right last,zero_add,add_zero,sum_add_distrib,
    sum_range_add,mul_add,mul_sum,mul_sum]
  congr 1
  · refine sum_congr rfl fun k hk => ?_
    have lt := mem_range.mp hk
    by_cases e : k%p=i
    · have nz : k ≠ 0 := by rintro rfl;simp at e;omega
      rw [ite_eq_left e,ite_eq_left e,part,ite_eq_left lt,lo,←mul_assoc,←Nat.cast_mul,
        Nat.mul_div_cancel' (hq.out.dvd_choose_self nz lt)]
    rw [ite_eq_right e,ite_eq_right e,mul_zero]
  refine sum_congr rfl fun k hk => ?_
  have lt := mem_range.mp hk
  rw [add_comm k q]
  by_cases e : (q+k)%p=i
  · have nz : k≠0 := by rintro rfl;rw [add_zero] at e;exact middle e
    rw [ite_eq_left e,ite_eq_left e,part,ite_eq_right (by omega : ¬ q+k<q),hi,
      Nat.add_sub_cancel_left,←mul_assoc,←Nat.cast_mul,
      Nat.mul_div_cancel' (hq.out.dvd_choose_self nz lt)]
  rw [ite_eq_right e,ite_eq_right e,mul_zero]

omit hq in
theorem progression {M : Type*} [AddCommMonoid M] {b : ℕ} (f : ℕ → M) (lt : i<p)
    (before : ∀ a<d, i+p*a<b) (after : b < i+p*d) :
    (∑ n ∈ range b, if n%p=i then f n else 0) =
      ∑ a ∈ range d, f (i+p*a) := by
  rw [←sum_filter]
  symm
  apply sum_bij (fun a _ => i+p*a)
  · intro a ha
    rw [mem_filter,mem_range,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]
    exact ⟨before _ (mem_range.mp ha),rfl⟩
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hp.out.pos (Nat.add_left_cancel h)
  · intro k hk
    obtain ⟨hb,he⟩ := mem_filter.mp hk
    rw [mem_range] at hb
    have e := Nat.mod_add_div k p
    rw [he] at e
    refine ⟨k/p,mem_range.mpr ?_,e⟩
    by_contra! h
    have := Nat.mul_le_mul_left p h
    omega
  exact fun _ _ => rfl

theorem zero (t : R) (pos : 0 < i) (lt : i<p)
    (before : ∀ a<d, i+p*a<2*q) (after : 2*q < i+p*d)
    (mid : ∀ a<d, i+p*a≠q) (z : bucket p q t i = 0) :
    ∑ a ∈ range d, π q (part q t (i+p*a)) = 0 := by
  have aux (n : ℕ) (le : n≤2*q) (e : n%p=i) : n/p<d ∧ i+p*(n/p)=n := by
    have eq := Nat.mod_add_div n p
    rw [e] at eq
    refine ⟨?_,eq⟩
    by_contra! h
    have := Nat.mul_le_mul_left p h
    omega
  have middle : q%p≠i := fun e => (mid _ (aux q (by omega) e).1) (aux q (by omega) e).2
  have last : (2*q)%p≠i := by
    intro e
    obtain ⟨a,b⟩ := aux _ le_rfl e
    exact (before _ a).ne b
  rw [wrap t pos middle last,progression _ lt before after] at z
  rw [←map_sum]
  exact VariableSlope.red_zero.mp z

#print axioms wrap
#print axioms zero

end
end Proofs.Beal.VariableOrbitSlopeResidue
