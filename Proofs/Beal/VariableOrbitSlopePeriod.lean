module

public import Proofs.Beal.VariableOrbitSlopeChebyshev
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! # Halving the period in trace coordinates

Every nontrivial reciprocal pair yields a root of U₍q₋₁₎/₂. The value
of Uₖ on this set can be read using indices strictly below (q−1)/2.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSlopePeriod
open Polynomial VariableOrbitSlopeChebyshev
noncomputable section
set_option maxHeartbeats 1150000

def clip (q k : ℕ) [Fact q.Prime] : (ZMod q)[X] :=
  if k<(q-1)/2 then U k else if k=(q-1)/2 then 0 else -U (q-1-k)

theorem small (q k : ℕ) [Fact q.Prime] (odd : Odd q) : (clip q k).natDegree≤(q-5)/2 := by
  obtain ⟨m,e⟩ := odd
  unfold clip
  split_ifs <;> simp only [natDegree_neg,natDegree_zero,VariableOrbitSlopeChebyshev.degree] <;>
    omega

variable {q k : ℕ} [hq : Fact q.Prime]
local notation "Q" => ZMod q

theorem reflect {u : Q} (nz : u≠0) (lt : k<q) : u^(q-1-k)=(u⁻¹)^k := by
  rw [inv_pow,←one_div,eq_div_iff (pow_ne_zero _ nz),←pow_add,Nat.sub_add_cancel (show k≤q-1 by omega),
    ZMod.pow_card_sub_one_eq_one nz]

theorem middle (odd : Odd q) {u : Q} (nz : u≠0) :
    u^((q-1)/2)=(u⁻¹)^((q-1)/2) := by
  obtain ⟨j,e⟩ := odd
  have h := reflect (k:=(q-1)/2) nz (by omega)
  rwa [show q-1-(q-1)/2=(q-1)/2 by omega] at h

theorem root (odd : Odd q) {u : Q} (nz : u≠0) (ne : u≠1) (neg : u≠ -1) :
    (U ((q-1)/2)).eval (VariableOrbitSlopeChebyshev.trace u)=0 := by
  have h := identity nz ((q-1)/2)
  rw [middle odd nz,sub_self] at h
  exact (mul_eq_zero.mp h).resolve_left (nonzero nz ne neg)

theorem value (odd : Odd q) {u : Q} (nz : u≠0) (lt : k<q) :
    (u-u⁻¹)*(clip q k).eval (VariableOrbitSlopeChebyshev.trace u)=u^k-(u⁻¹)^k := by
  unfold clip
  split
  · exact identity nz _
  split
  · rename_i e
    rw [e,eval_zero,mul_zero,middle odd nz,sub_self]
  rw [eval_neg,mul_neg,identity nz,reflect nz lt,reflect (inv_ne_zero nz) lt,
    inv_inv,neg_sub]

#print axioms small
#print axioms root
#print axioms value

end
end Proofs.Beal.VariableOrbitSlopePeriod
