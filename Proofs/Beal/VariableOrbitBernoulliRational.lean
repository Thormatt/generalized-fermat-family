module

public import Proofs.Beal.VariableOrbitBernoulliReduction
public import Proofs.Beal.VariableOrbitBernoulliFinite
public import Proofs.Beal.VariableOrbitSafeIntervals
import Mathlib.Tactic

/-! # The quadratic generalized Bernoulli numbers at every odd degree below q -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBernoulliRational
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset MonoidAlgebra
open VariableOrbitProgressionConvolution (R M z pack coeff_pack two_unit two_ne)
open VariableOrbitUniversalCut (label prime_ne)
open VariableOrbitUniversalRows (partialSum)
open VariableOrbitUniversalAlgebra (A B C P)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "U" => (ZMod p)ˣ
local notation "F" => ZMod q
open VariableOrbitBernoulliFinite (row)
open VariableOrbitBernoulliIntegral (Red)
open VariableOrbitSafeParity (signed signed_sum)

def entry (p n a : ℕ) : ℚ :=
  (p:ℚ)^(n-1) * (((Polynomial.bernoulli n).eval ((a:ℚ)/p) - _root_.bernoulli n) / (n:ℚ))

def generalized (p n : ℕ) [Fact p.Prime] : ℚ :=
  (p:ℚ)^(n-1) * ∑ i : (ZMod p)ˣ,
    (Polynomial.bernoulli n).eval (((i:ZMod p).val:ℚ)/p) * (legendreSym p (i:ZMod p).val:ℚ)

variable {n r : ℕ} (ne : p≠q) (pos : 0<n) (lt : n<q)

include ne pos lt in
theorem rational (i : U) : Red q (entry p n (i:ZMod p).val) ((row p q n).coeff i) := by
  rw [entry,row,coeff_pack,VariableOrbitBernoulliFinite.divided]
  exact ((Red.natCast p).pow (n-1)).mul
    (VariableOrbitBernoulliReduction.reduce pos lt (Red.frac _ _ (prime_ne ne)))

theorem total (large : 2<p) :
    (∑ i : U, (legendreSym p (i:ZMod p).val:ℚ))=0 := by
  have raw : (∑ i : U, legendreSym p (i:ZMod p).val) =
      ∑ a : ZMod p, quadraticChar (ZMod p) a := by
    apply Fintype.sum_of_injective (fun i : U => (i:ZMod p)) Units.val_injective
    · intro a bad
      have z : a=0 := by
        by_contra nz
        exact bad ⟨Units.mk0 a nz,rfl⟩
      rw [z,quadraticChar_zero]
    intro i
    rw [legendreSym,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [←Int.cast_sum,raw,quadraticChar_sum_zero (by rw [ringChar.eq (ZMod p) p];omega),
    Int.cast_zero]

theorem expand (large : 2<p) :
    generalized p n / (n:ℚ) =
      ∑ i : U, entry p n (i:ZMod p).val * (legendreSym p (i:ZMod p).val:ℚ) := by
  have point (i : U) :
      entry p n (i:ZMod p).val * (legendreSym p (i:ZMod p).val:ℚ) =
      ((p:ℚ)^(n-1) / n) *
      ((Polynomial.bernoulli n).eval (((i:ZMod p).val:ℚ)/p) * (legendreSym p (i:ZMod p).val:ℚ)
      - _root_.bernoulli n * (legendreSym p (i:ZMod p).val:ℚ)) := by unfold entry;ring
  simp only [point,←mul_sum,sum_sub_distrib,total large,mul_zero,sub_zero,generalized]
  ring

include ne pos lt in
theorem reduction (safe : p=2*r+1) (ro : Odd r) :
    Red q (generalized p n / (n:ℚ)) (signed r (row p q n)) := by
  have high : 2<p := by obtain ⟨k,hk⟩ := ro;omega
  rw [expand high,signed_sum]
  apply Red.sum
  intro i _
  rw [VariableOrbitSafeIntervals.symbol safe]
  exact (rational ne pos lt i).mul (Red.intCast _)

#print axioms rational
#print axioms total
#print axioms expand
#print axioms reduction

end
end Proofs.Beal.VariableOrbitBernoulliRational
