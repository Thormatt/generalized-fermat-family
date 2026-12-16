module

public import Proofs.Beal.VariableOrbitRankBase
public import Proofs.Beal.VariableOrbitRankLabels
import Mathlib.Tactic

/-! # Four independent tangents from the prime-field certificate

Both reciprocal orderings work. A common nonzero residue-field factor
is allowed, even when that factor lies outside the prime field.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankCertified
noncomputable section

open Finset VariableOrbitRankKlein
open VariableOrbitRankOrbit (tangent)
open VariableOrbitJacobiLinear (Certificate)
set_option maxHeartbeats 1000000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [Algebra (ZMod q) K] {w : K}
local notation "P" => ZMod p
local notation "Q" => ZMod q

theorem scale {I : Type*} [Fintype I] (x : I → K) (ind : LinearIndependent Q x)
    {c : K} (nz : c ≠ 0) : LinearIndependent Q (fun i => c*x i) := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro a sum
  refine Fintype.linearIndependent_iff.mp ind a ?_
  apply mul_left_cancel₀ nz
  rw [mul_zero,mul_sum]
  simp only [Algebra.smul_def] at sum ⊢
  simp_rw [mul_left_comm c]
  exact sum

variable (hw : IsPrimitiveRoot w p) (big : 32 < p) (ne : p ≠ q) (large : 2 < q)
    {L : ℕ → ℕ} (base : VariableOrbitJacobiLinear.Certificate q (-1:(ZMod p)ˣ) L)

include hw big ne large L base

theorem rank (size : 2*orderOf ((q:P)^2) = p-1) :
    LinearIndependent Q (orbit (tangent w) (1:P) 3 4 12) ∧
    LinearIndependent Q (orbit (tangent w) (1:P) 12 4 3) := by
  have two : (2:Q) ≠ 0 := by
    exact_mod_cast (show ((2:ℕ):Q) ≠ 0 from
      (ZMod.natCast_eq_zero_iff 2 q).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) large))
  apply VariableOrbitRankLabels.rank big two (tangent w) (VariableOrbitRankOrbit.neg hw)
  intro x h
  exact VariableOrbitRankBase.independent hw ne large size base x h.2.1 h.2.2

theorem half (degree : Odd (orderOf (q:P))) (size : 2*orderOf (q:P) = p-1) :
    LinearIndependent Q (orbit (tangent w) (1:P) 3 4 12) ∧
    LinearIndependent Q (orbit (tangent w) (1:P) 12 4 3) := by
  apply rank hw big ne large base
  rw [Nat.Coprime.orderOf_pow (Nat.coprime_two_right.mpr degree),size]

theorem scaled (degree : Odd (orderOf (q:P))) (size : 2*orderOf (q:P) = p-1)
    {c : K} (nz : c ≠ 0) :
    LinearIndependent Q (fun i => c * orbit (tangent w) (1:P) 3 4 12 i) ∧
    LinearIndependent Q (fun i => c * orbit (tangent w) (1:P) 12 4 3 i) := by
  obtain ⟨a,b⟩ := half hw big ne large base degree size
  exact ⟨scale _ a nz,scale _ b nz⟩

#print axioms scale
#print axioms rank
#print axioms half
#print axioms scaled

end
end Proofs.Beal.VariableOrbitRankCertified
