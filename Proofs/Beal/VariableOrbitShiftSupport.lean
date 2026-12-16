module

public import Proofs.Beal.VariableOrbitShiftTransform
import Mathlib.Tactic

/-! # A trace supported at zero and the two nearest shifts

The constant frequency is absent. The only possible transform
of this even trace is a constant times the tame delta.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftSupport
open Finset
open VariableOrbitRayOrbitSum (phase)
open VariableOrbitRayWildAxis (delta)
open VariableOrbitRayAxisOrbit (target away)
open VariableOrbitShiftTangent (traced opposite even)
open VariableOrbitShiftTransform (freq phase_pow formula)
noncomputable section
set_option maxHeartbeats 1000000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [Finite K] [Algebra (ZMod q) K] {w : K}
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "ι" => algebraMap Q K
local notation "D" => Module.finrank Q K

theorem empty (hw : IsPrimitiveRoot w p) {u : P}
    (miss : ∀ j < D, (q:P)^j ≠ u ∧ -((q:P)^j) ≠ u) : freq q w u = 0 := by
  rw [formula hw]
  apply sum_eq_zero
  intro j hj
  obtain ⟨a,b⟩ := miss j (mem_range.mp hj)
  simp [a,b]

theorem at_orbit (hw : IsPrimitiveRoot w p) (large : 2<p)
    (ord : orderOf (q:P) = D) (odd : Odd D) {j : ℕ} (lt : j < D) :
    freq q w ((q:P)^j) = (p:K) * target q (phase w ((q:P)^j)) := by
  have per := IsPrimitiveRoot.iff_orderOf.mpr ord
  have off (i : ℕ) : -((q:P)^i) ≠ (q:P)^j := by
    intro e
    have a := congrArg (· ^ D) e
    simp only [odd.neg_pow,pow_right_comm (q:P) _ D,per.pow_eq_one,one_pow] at a
    have ne : (2:P) ≠ 0 := by
      have : ((2:ℕ):P) ≠ 0 :=
        mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) large)
      exact_mod_cast this
    apply ne
    rw [show (2:P) = 1+1 by norm_num,← neg_eq_iff_add_eq_zero]
    exact a
  rw [formula hw,sum_eq_single_of_mem j (mem_range.mpr lt)]
  · simp [off]
  intro i hi ne
  have n : (q:P)^i ≠ (q:P)^j := fun e => ne (per.pow_inj (mem_range.mp hi) lt e)
  simp [n,off]

theorem shape (hw : IsPrimitiveRoot w p) (large : 2<p)
    (supp : ∀ h : P, h ≠ 0 → h ≠ 1 → h ≠ -1 → traced q w h 1 = 0) :
    ∃ C : K, ∀ u : P, freq q w u = C * delta ((phase w u)^q) := by
  let A := ι (traced q w 0 (1:P))
  let B := ι (traced q w 1 (1:P))
  have ne : (-1:P) ≠ 1 := by
    intro e
    have a : ((2:ℕ):P) = 0 := by
      rw [show ((2:ℕ):P)=1+1 by norm_num,← neg_eq_iff_add_eq_zero]
      exact e
    exact Nat.not_dvd_of_pos_of_lt (by decide) large ((ZMod.natCast_eq_zero_iff 2 p).mp a)
  have spread (h : P) : ι (traced q w h 1) =
      (if h=0 then A else 0) + (if h=1 then B else 0) + (if h= -1 then B else 0) := by
    by_cases a : h=0
    · simp [a,A]
    by_cases b : h=1
    · simp [b,B,Ne.symm ne]
    by_cases c : h= -1
    · simp [c,even,B,ne]
    simp [a,b,c,supp h a b c]
  have form (u : P) : freq q w u =
      A + B*(phase w u^q)⁻¹ + B*(phase w u^q) := by
    rw [freq]
    simp only [spread,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',
      mem_univ,ite_true,one_mul,neg_one_mul,neg_neg]
    rw [opposite hw,phase_pow hw.pow_eq_one,mul_comm u]
    simp [phase]
  have z : freq q w (0:P) = 0 :=
    empty hw fun j _ => ⟨pow_ne_zero j (away hw),neg_ne_zero.mpr (pow_ne_zero j (away hw))⟩
  rw [form] at z
  simp only [phase,ZMod.val_zero,pow_zero,one_pow,inv_one,mul_one] at z
  refine ⟨-B,fun u => ?_⟩
  rw [form,delta]
  linear_combination z

#print axioms at_orbit
#print axioms shape

end
end Proofs.Beal.VariableOrbitShiftSupport
