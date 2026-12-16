module

public import Proofs.Beal.VariableOrbitGaussMoment
import Mathlib.Tactic

/-! # The reduced coefficients of a twisted Gauss sum -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitGaussLeading
open VariableOrbitGaussMoment
noncomputable section
set_option maxHeartbeats 600000

variable {R : Type*} [CommRing R] {q k : ℕ} [Fact q.Prime]


/-- The coefficients in the parameter ξ − 1, before reduction. -/
def coeff (q : ℕ) [Fact q.Prime] (c : (ZMod q)ˣ → R) (j : ℕ) : R :=
  ∑ x : (ZMod q)ˣ, c x * (((x:ZMod q).val.choose j):R)

variable {c : (ZMod q)ˣ → R} (φ : R →+* ZMod q)
   (residue : ∀ x : (ZMod q)ˣ, φ (c x) * (x:ZMod q)^k=1)
include residue

theorem value (j : ℕ) : φ (coeff q c j) = moment q k j := by
  simp only [coeff,moment,map_sum,map_mul,map_natCast]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [eq_inv_of_mul_eq_one_left (residue x)]

theorem vanish {j : ℕ} (hj : j<k) (hk : k<q-1) : φ (coeff q c j) = 0 :=
  (value φ residue j).trans (below hj hk)

theorem factorial (hk : k<q-1) :
    φ (coeff q c k) * (k.factorial:ZMod q) = -1 := by
  rw [value φ residue,diagonal hk]

theorem unit (hk : k<q-1) : φ (coeff q c k) ≠ 0 := by
  rw [value φ residue]
  exact leading hk

#print axioms vanish
#print axioms factorial
#print axioms unit
end
end Proofs.Beal.VariableOrbitGaussLeading
