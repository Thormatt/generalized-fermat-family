module

public import Proofs.Beal.VariableOrbitRankInfinitySign
public import Proofs.Beal.VariableOrbitRankOrbit
import Mathlib.Tactic

/-! # A single choice of ordering at every residue phase

At odd half order, Frobenius and inversion send a primitive root to
every other primitive phase. The cross ratio is fixed under inversion,
so each ordering which works at the initial phase works everywhere.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinityPlaces
noncomputable section
set_option maxHeartbeats 1500000

open VariableOrbitRayOrbitSum (phase)
open VariableOrbitRankInfinityDistinct (C)
open VariableOrbitRankInfinitySign (C_inv map_C)
open VariableOrbitRankOrbit (direction move inverse)
variable {K : Type*} [Field K] {p q : ℕ} [hp : Fact p.Prime] [Fact q.Prime]
    [CharP K q] {w : K} (hw : IsPrimitiveRoot w p)

include hw

theorem transport (size : 2*orderOf ((q:ZMod p)^2) = p-1)
    {o : Bool} (initial : 2*C o w-1 ≠ 0) {b : ZMod p} (nz : b ≠ 0) :
    2*C o (phase w b)-1 ≠ 0 := by
  obtain ⟨n,e⟩ := direction size nz
  have f : phase w (1:ZMod p) = w := by rw [phase,ZMod.val_one,pow_one]
  have h := (map_ne_zero (iterateFrobenius K q n)).mpr initial
  rw [map_sub,map_mul,map_ofNat,map_C,map_one,iterateFrobenius_def,
    ← f,← move hw,mul_one] at h
  rcases e with e|e
  · rwa [e] at h
  · rwa [e,inverse hw,C_inv] at h

variable (degree : Odd (orderOf (q:ZMod p))) (size : 2*orderOf (q:ZMod p) = p-1)
include degree size

theorem half {o : Bool} (initial : 2*C o w-1 ≠ 0) {b : ZMod p} (nz : b ≠ 0) :
    2*C o (phase w b)-1 ≠ 0 := by
  apply transport (q:=q) hw _ initial nz
  rw [Nat.Coprime.orderOf_pow (Nat.coprime_two_right.mpr degree),size]

omit degree size in
theorem choose (three : (3:K) ≠ 0)
    (odd : Odd (orderOf (q:ZMod p))) (n : 2*orderOf (q:ZMod p) = p-1) :
    ∃ o : Bool, ∀ b : ZMod p, b ≠ 0 → 2*C o (phase w b)-1 ≠ 0 := by
  obtain ⟨o,h⟩ := VariableOrbitRankInfinityChoice.choose w three
  exact ⟨o,fun _ => half hw odd n h⟩

theorem everywhere {o : Bool} (initial : 2*C o w-1 ≠ 0)
    {z : K} (hz : IsPrimitiveRoot z p) : 2*C o z-1 ≠ 0 := by
  obtain ⟨i,hi,e⟩ := hw.eq_pow_of_pow_eq_one hz.pow_eq_one
  have val : phase w (i:ZMod p) = z := by rw [phase,ZMod.val_natCast_of_lt hi,e]
  have nz : (i:ZMod p) ≠ 0 := by
    intro iz
    rw [iz,phase,ZMod.val_zero,pow_zero] at val
    exact hz.ne_one hp.out.one_lt val.symm
  exact val ▸ half hw degree size initial nz

#print axioms transport
#print axioms half
#print axioms choose
#print axioms everywhere

end
end Proofs.Beal.VariableOrbitRankInfinityPlaces
