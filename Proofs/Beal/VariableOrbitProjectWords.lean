module

public import Proofs.Beal.VariableOrbitRayUnitTransfer
import Mathlib.Tactic

/-! # One and two entries of the circular-unit criterion -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectWords
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableRealFactor VariableUnits
open VariableOrbitRayUnitTransfer (Test)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [NumberField K] {z : K} (hz : IsPrimitiveRoot z p)

local notation "iK" => embed K
local notation "e" => (fun j : J p => iK (circular hz j : O K))
variable (test : Test q hz)
include test

/-- A nonzero exponent below q detected in a single column. -/
theorem single (j : J p) {n : ℕ} (pos : 0<n) (lt : n<q)
    (w : 𝓞 K) (r : ℤ) (good : ¬ (q:ℤ) ∣ r)
    (eq : (q:𝓞 K)^2 ∣ (e j)^n*w^q-(r:𝓞 K)) : False := by
  let a : Word p q := fun i => if i=j then n else 0
  have val : (a j).val=n := by simp [a,ZMod.val_natCast_of_lt lt]
  have zero : a=0 := by
    apply test a w r good
    rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ _),val]
    · exact eq
    intro i _ ne
    simp [a,ne]
  rw [zero,Pi.zero_apply,ZMod.val_zero] at val
  omega

/-- Two distinct positions with exponents 3 and q-1. -/
theorem pair (large : 3<q) (j k : J p) (diff : j ≠ k)
    (w : 𝓞 K) (r : ℤ) (good : ¬ (q:ℤ) ∣ r)
    (eq : (q:𝓞 K)^2 ∣ ((e j)^3*(e k)^(q-1))*w^q-(r:𝓞 K)) : False := by
  let a : Word p q := fun i => if i=j then ((3:ℕ):ZMod q) else if i=k then ((q-1:ℕ):ZMod q) else 0
  have vj : (a j).val=3 := by
    rw [show a j=((3:ℕ):ZMod q) by simp [a],ZMod.val_natCast_of_lt large]
  have vk : (a k).val=q-1 := by
    rw [show a k=((q-1:ℕ):ZMod q) by simp [a,diff.symm],
      ZMod.val_natCast_of_lt (by omega)]
  have zero : a=0 := by
    apply test a w r good
    rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      Finset.prod_eq_single_of_mem k (Finset.mem_erase.mpr ⟨diff.symm,Finset.mem_univ k⟩),vj,vk]
    · exact eq
    intro i hi ne
    simp [a,ne,(Finset.mem_erase.mp hi).1]
  rw [zero,Pi.zero_apply,ZMod.val_zero] at vj
  omega

#print axioms single
#print axioms pair

end
end Proofs.Beal.VariableOrbitProjectWords
