module

public import Proofs.Beal.VariableOrbitTracePattern
public import Proofs.Beal.VariableOrbitTracePacking
public import Proofs.Beal.VariableOrbitHalfTrace
import Mathlib.Tactic

/-! # Trace values and a uniform upper bound on concentration -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTraceSubset
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset VariableOrbitTracePattern
open VariableOrbitSafeTrace (moment)
open VariableOrbitTracePacking (fiber good)
variable {p q : ℕ} [hq : Fact q.Prime] {u : Finset ℕ}
local notation "Q" => ZMod q

def weight (q i : ℕ) : ZMod q := (i:ZMod q)^2

theorem nz (i : ℕ) (hi : i ∈ band q) : weight q i ≠ 0 := by
  obtain ⟨lt,pr,_⟩ := mem.mp hi
  exact pow_ne_zero _ ((ZMod.natCast_eq_zero_iff _ _).not.mpr
    (Nat.not_dvd_of_pos_of_lt pr.pos lt))

theorem inj : Set.InjOn (weight q) (band q) := by
  intro i hi j hj e
  obtain ⟨li,_,bi⟩ := mem.mp hi
  obtain ⟨lj,_,bj⟩ := mem.mp hj
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
  · simpa only [ZMod.val_natCast_of_lt li,ZMod.val_natCast_of_lt lj] using congrArg ZMod.val h
  have z : q ∣ i+j := (ZMod.natCast_eq_zero_iff _ _).mp
    (by rw [Nat.cast_add,h,neg_add_cancel])
  obtain ⟨k,hk⟩ := z
  have : k < 2 := (Nat.mul_lt_mul_left hq.out.pos).mp (by omega)
  interval_cases k <;> omega

theorem bound (a : Q) :
    ((band q).card+2)*(fiber (band q) (weight q) a).card ≤ 2*2^(band q).card :=
  VariableOrbitTracePacking.bound nz inj a

variable (large : 7≤q) (sub : u⊆band q) [hp : Fact p.Prime] (s : Pattern q p u)
include large sub s

theorem formula : moment p q= -2*∑ i ∈ u, weight q i := by
  have term (i : ℕ) (hi : i ∈ range q) :
      (i:Q)^2 * (legendreSym p i:Q) =
        (i:Q)^2 + -2 * (if i ∈ u then weight q i else 0) := by
    by_cases z : i=0
    · subst i
      simp [weight]
    rw [values large sub s i (Nat.pos_of_ne_zero z) (mem_range.mp hi)]
    split <;> simp [weight]
    ring
  have e : (range q).filter (· ∈ u) = u := by
    ext i
    rw [mem_filter]
    exact and_iff_right_of_imp (fun h => mem_range.mpr (mem.mp (sub h)).1)
  rw [moment,sum_congr rfl term,sum_add_distrib,VariableOrbitProgressionScore.squares (by omega),
    zero_add,←mul_sum,←sum_filter,e]

theorem valid :
    moment p q ≠ 0 ↔ u ∈ good (band q) (weight q) 0 := by
  have ne : (2:Q)≠0 := by
    rw [←Nat.cast_two,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  rw [formula large sub s,good,mem_filter,mem_powerset,and_iff_right sub,
    mul_ne_zero_iff,and_iff_right (neg_ne_zero.mpr ne)]

#print axioms inj
#print axioms bound
#print axioms formula
#print axioms valid

end
end Proofs.Beal.VariableOrbitTraceSubset
