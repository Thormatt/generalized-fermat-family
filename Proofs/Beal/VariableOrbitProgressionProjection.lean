module

public import Proofs.Beal.VariableOrbitJacobiAxisFold
public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic

/-! # Project the folded square score onto a single character -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProgressionProjection
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitJacobiAxisFold (score mark)
variable {p q d : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "P" => ZMod p
local notation "Q" => ZMod q

def packet (q d : ℕ) (z : P) : ZMod q :=
  ∑ t ∈ range q, (t:ZMod q)^2*((if z=(-(t:P))^d then 1 else 0) -
    (if z=(t:P)^d then 1 else 0))

omit hq in
theorem at_label (y : P) : packet q d (y^d)=score q d y := rfl

theorem vanish (empty : ∀ y : P, score q d y=0) (z : P) : packet q d z=0 := by
  by_cases h : ∃ y : P, y^d=z
  · obtain ⟨y,rfl⟩ := h
    exact empty y
  have ne (y : P) : z≠y^d := fun e => h ⟨y,e.symm⟩
  simp [packet,ne]

theorem project (empty : ∀ y : P, score q d y=0) (f : P → Q) :
    ∑ t ∈ range q, (t:Q)^2 * (f ((-(t:P))^d) - f ((t:P)^d))=0 := by
  have zero : ∑ z : P, f z * packet q d z=0 := by simp [vanish empty]
  simp only [packet,mul_sum] at zero
  rw [sum_comm] at zero
  refine Eq.trans (sum_congr rfl ?_) zero
  intro t _
  simp only [mul_left_comm (f _) ((t:Q)^2),←mul_sum]
  simp [mul_sub,sum_sub_distrib,mul_ite]

def sign (q : ℕ) (y : P) : ZMod q := (quadraticChar P y : ℤ)

theorem signs (mod : p%4=3) (odd : Odd d) (t : ℕ) :
    sign q ((-(t:P))^d) - sign q ((t:P)^d) = -2*(legendreSym p t:Q) := by
  have neg : quadraticChar P (-1) = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr
    (fun h => (ZMod.exists_sq_eq_neg_one_iff.mp h) mod)
  have e : quadraticChar P ((t:P)^d) = legendreSym p t := by
    rw [map_pow,legendreSym,Int.cast_natCast]
    by_cases zero : (t:P)=0
    · rw [zero,quadraticChar_zero,zero_pow odd.pos.ne']
    obtain ⟨k,rfl⟩ := odd
    rw [pow_succ,pow_mul,quadraticChar_sq_one zero,one_pow,one_mul]
  rw [odd.neg_pow,sign,sign,←neg_one_mul ((t:P)^d),map_mul,neg,e]
  push_cast
  ring

#print axioms project
#print axioms signs

end
end Proofs.Beal.VariableOrbitProgressionProjection
