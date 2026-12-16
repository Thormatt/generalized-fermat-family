module

public import Proofs.Beal.VariableOrbitSumChain
public import Proofs.Beal.VariableOrbitSumRank
import Mathlib.Tactic

/-! # Evaluate twisted and signed orbit words on additive coordinates -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSumScore
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitSumAffine (indices eval)
open VariableOrbitSumCoefficients (score)
open VariableOrbitSumDifference (twisted)
open VariableOrbitWordTransfer (word)

variable {I G : Type*} [CommGroup G] {q : ℕ} [Fact q.Prime]

/-- An additive coordinate on the ambient multiplicative group. -/
structure Digit (q : ℕ) (G : Type*) [CommGroup G] where
  read : G → ZMod q
  add : ∀ x y, read (x*y)=read x + read y

namespace Digit
variable (d : Digit q G)

theorem one : d.read 1=0 := by
  simpa using (d.add 1 1).symm

theorem inv (x : G) : d.read (x⁻¹) = -d.read x := by
  apply eq_neg_of_add_eq_zero_left
  rw [←d.add,inv_mul_cancel,d.one]

theorem pow (x : G) (n : ℕ) : d.read (x^n)=d.read x*n := by
  induction n with
  | zero => simp [d.one]
  | succ n ih => rw [pow_succ,d.add,ih,Nat.cast_succ,mul_add,mul_one]

theorem zpow (x : G) (k : ℤ) : d.read (x^k)=d.read x*k := by
  cases k with
  | ofNat n => simp [d.pow]
  | negSucc n => rw [zpow_negSucc,d.inv,d.pow];push_cast;ring

theorem weighted (v : I → G) (u : List (I × ℤ)) :
    d.read (eval v u) = score (fun i => d.read (v i)) u := by
  induction u with
  | nil => simp [eval,score,d.one]
  | cons t u ih =>
    obtain ⟨i,c⟩ := t
    rw [eval,d.add,d.zpow,ih,score]

theorem signed (R : G →* G) (x : G) (r : ℕ) (j : I → ℕ) (u : List (I × ℤ)) :
    d.read (word R x (twisted r (indices j u))) =
      score (fun i => d.read ((R^[j i] x)^(r^(j i):ℕ))) u := by
  induction u with
  | nil => simp [indices,twisted,word,score,d.one]
  | cons t u ih =>
    obtain ⟨i,c⟩ := t
    rw [show twisted r (indices j ((i,c)::u)) =
      (j i,(r:ℤ)^(j i)*c)::twisted r (indices j u) from rfl,
      word,d.add,d.zpow,ih,score,d.pow]
    push_cast
    ring

#print axioms weighted
#print axioms signed
end Digit

end
end Proofs.Beal.VariableOrbitSumScore
