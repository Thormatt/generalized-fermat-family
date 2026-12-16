module

public import Proofs.Beal.VariableOrbitTwinCorr
import Mathlib.Tactic

/-! # Short integer evaluations of the Jacobi logarithmic moments -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinMoment
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitRoomFourier (corr moment)
open VariableOrbitTwinCorr (digit)
variable {N q ℓ n p : ℕ} [NeZero N]

def accumulate (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => accumulate f k + f k

theorem range_eq (f : ℕ → ℕ) (k : ℕ) :
    accumulate f k = ∑ i ∈ range k, f i := by
  induction k with
  | zero => simp [accumulate]
  | succ k ih => rw [accumulate,ih,sum_range_succ]

theorem integral (f : ℕ → ℕ) (g : ZMod N → ZMod q)
    (eq : ∀ i : ZMod N, (f i.val:ZMod q)=g i) :
    (((accumulate f N % q : ℕ)):ZMod q) = ∑ i, g i := by
  rw [VariableOrbitCyclicProduct.reduce_cast (ZMod.natCast_self q),range_eq,Nat.cast_sum]
  apply sum_bij (fun (i : ℕ) _ => (i:ZMod N))
  · exact fun _ _ => mem_univ _
  · intro i hi j hj e
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hi),
      Nat.mod_eq_of_lt (mem_range.mp hj)] using congrArg ZMod.val e
  · exact fun j _ => ⟨j.val,mem_range.mpr j.val_lt,ZMod.natCast_zmod_val _⟩
  intro i hi
  have h := eq i
  rwa [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hi)] at h

def evaluate (N p q n b H w j : ℕ) : ℕ :=
  accumulate (fun i => digit b H i * i^n * w^((j*i)%p)) N % q

variable [Fact q.Prime]

theorem formula (c : ZMod N → ℕ) {b H w : ℕ}
    (table : ∀ i : ZMod N, digit b H i.val=corr c i)
    (root : (w:ZMod q)^p=1) (split : (ℓ:ZMod q)=1) (j : ℕ) :
    (evaluate N p q n b H w j:ZMod q) = moment c ℓ n ((w:ZMod q)^j) := by
  rw [evaluate,moment,split,inv_one,one_mul]
  apply integral
  intro i
  rw [table,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,←pow_mul,
    ←pow_eq_pow_mod _ root]

#print axioms integral
#print axioms formula

end
end Proofs.Beal.VariableOrbitTwinMoment
