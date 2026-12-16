module

public import Proofs.Beal.VariableOrbitJacobiTranslate
public import Proofs.Beal.VariableOrbitRayTraceProfile
import Mathlib.Tactic

/-! # Automatic visibility of the infinity tangent from Jacobi weights

In odd minimal degree any certified automorphism outside the Frobenius
subgroup suffices. Complex conjugation is always outside that subgroup.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiInfinity
open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitJacobiTranslate (member signed neg symmetric second)
open VariableOrbitJacobiRowTest (row)
open VariableOrbitRayTraceProfile (Infinity)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500

variable {p q d : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {s : (ZMod p)ˣ} {L : ℕ → ℕ}
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "U" => (ZMod p)ˣ

theorem minus (large : 2<p) (odd : Odd d) : ((-1:U):P)^d≠1 := by
  rw [Units.val_neg,Units.val_one,odd.neg_pow,one_pow]
  intro e
  have h := neg_add_cancel (1:P)
  rw [e,one_add_one_eq_two] at h
  exact VariableOrbitJacobiRowTest.two (hp.out.odd_of_ne_two large.ne') h

theorem separate (large : 2<p) (odd : Odd q) (degree : Odd d) (out : (s:P)^d≠1) :
    signed q d s ≠ signed q d (1:U) := by
  have unit : signed q d (1:U)=1 := by
    rw [signed,member,member,ite_eq_right (minus large degree),sub_zero,
      Units.val_one,one_pow,ite_eq_left rfl]
  rw [unit,signed,member,ite_eq_right out,member]
  split
  · rw [zero_sub]
    intro e
    have h := neg_add_cancel (1:Q)
    rw [e,one_add_one_eq_two] at h
    exact VariableOrbitJacobiRowTest.two odd h
  · exact (sub_zero _).trans_ne zero_ne_one

theorem automatic (large : 2<p) (odd : Odd q) (degree : Odd d)
    (ord : orderOf (q:P)=d) (test : Certificate q s L) (out : (s:P)^d≠1) :
    Infinity p q d := by
  have : NeZero d := ⟨degree.pos.ne'⟩
  have per := IsPrimitiveRoot.iff_orderOf.mpr ord
  unfold Infinity
  by_contra! empty
  apply separate large odd degree out
  apply VariableOrbitJacobiRowTest.second odd test neg (symmetric s)
  intro b
  rw [second per,empty]

theorem conjugation (large : 2<p) (odd : Odd q) (degree : Odd d)
    (ord : orderOf (q:P)=d) (test : Certificate q (-1:U) L) : Infinity p q d :=
  automatic large odd degree ord test (minus large degree)

#print axioms minus
#print axioms separate
#print axioms automatic
#print axioms conjugation
end
end Proofs.Beal.VariableOrbitJacobiInfinity
