module

public import Proofs.Beal.VariableOrbitCyclicPack
import Mathlib.Tactic

/-! # A single modular reduction realizes cyclic folding without carries -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCyclicFold
open Finset VariableOrbitCyclicProduct VariableOrbitCyclicPack
noncomputable section

variable {n : ℕ} [NeZero n] {b q r : ℕ}
local notation "V" => ZMod n → ℕ

def vec (n : ℕ) (u : ℕ → ℕ) : ZMod n → ℕ := fun i => u i.val

theorem coeffs {R : Type*} [CommSemiring R] (x : R) (u : V) :
    value x u=∑ i ∈ range n, (u i:R) * x^i := by
  symm
  unfold value
  apply sum_bij (fun (i : ℕ) _ => (i:ZMod n))
  · exact fun _ _ => mem_univ _
  · intro i hi j hj eq
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hi),
      Nat.mod_eq_of_lt (mem_range.mp hj)] using congrArg ZMod.val eq
  · exact fun j _ => ⟨j.val,mem_range.mpr j.val_lt,ZMod.natCast_zmod_val _⟩
  intro i hi
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hi)]

theorem terms {R : Type*} [CommSemiring R] (x : R) (n : ℕ) [NeZero n] (u : ℕ → ℕ) :
    value x (vec n u)=∑ i ∈ range n, (u i:R) * x^i := by
  rw [coeffs]
  refine sum_congr rfl fun i hi => ?_
  rw [vec,ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hi)]

theorem cast {R : Type*} [CommSemiring R] (b n : ℕ) [NeZero n] (u : ℕ → ℕ) :
    (pack b n u:R) = value (b:R) (vec n u) := by
  rw [formula,terms]
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]

theorem radix (hb : 0 < b) (n : ℕ) : (b:ZMod (b^n-1))^n=1 := by
  have z : ((↑(b^n-1:ℕ)):ZMod (b^n-1))=0 := ZMod.natCast_self _
  rw [Nat.cast_sub (pow_pos hb n),Nat.cast_pow,Nat.cast_one,sub_eq_zero] at z
  exact z

theorem reduce (u : V) (small : ∀ i, u i+1 < b)
    (eq : (r:ZMod (b^n-1)) = value (b:ZMod (b^n-1)) u) :
    r%(b^n-1) = pack b n (fun i => u i) := by
  let f (i : ℕ) := u (i:ZMod n)
  have lt := strict (n:=n) (u:=f) (NeZero.pos n) (fun i _ => small _)
  have same : vec n f = u := by
    funext i
    simp only [vec,f,ZMod.natCast_zmod_val]
  have e : (r:ZMod (b^n-1)) = pack b n f := by rw [cast,same,eq]
  exact Eq.trans ((ZMod.natCast_eq_natCast_iff _ _ _).mp e) (Nat.mod_eq_of_lt lt)

theorem sound {R : Type*} [CommSemiring R] (zero : (q:R)=0) (x : R)
    (u : V) (small : ∀ i, u i+1 < b)
    (eq : (r:ZMod (b^n-1)) = value (b:ZMod (b^n-1)) u)
    (test : check q b n (r%(b^n-1)) 1) : value x u=1 := by
  rw [reduce u small eq] at test
  apply VariableOrbitCyclicProduct.one zero
  intro i
  have e := checked (u:=fun j => u (j:ZMod n)) (fun i _ => Nat.lt_of_succ_lt (small _))
    test i.val i.val_lt
  simpa only [ZMod.natCast_zmod_val,ZMod.val_eq_zero] using e

#print axioms cast
#print axioms reduce
#print axioms sound
end
end Proofs.Beal.VariableOrbitCyclicFold
