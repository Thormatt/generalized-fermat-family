module

public import Proofs.Beal.VariableOrbitRoomCubicConstants
public import Proofs.Beal.VariableOrbitRoomCubicLeading
import Mathlib.Tactic

/-! # The first transported moment of the common cubic profile is nonzero -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicFirst
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500

open VariableOrbitRoomCubicConstants (profile H J J_pow)
open VariableOrbitRoomCubicCenter (center_ne)
open VariableOrbitRoomCubicCusp (last)
open VariableOrbitRoomCubicOrient (C)
open VariableOrbitRankInfinityPoint (scale)
open VariableSplitSamples (transport)

variable {K : Type*} [Field K] [Finite K] {p q g : ℕ} [Fact p.Prime] [Fact q.Prime]
    [CharP K q] {w γ : K}

theorem first (hw : IsPrimitiveRoot w p) (big : 32<p) (large : 7≤q)
    (degree : Odd (orderOf (q:ZMod p))) (size : 2*orderOf (q:ZMod p)=p-1)
    (hg : 2*g+1=q) (nγ : γ≠0) : profile q g γ (scale (C w)) 0 ≠ 0 := by
  have two : (2:K)≠0 := VariableCusp.residue_two_ne hg
  have three : (3:K)≠0 := by
    simpa using (CharP.cast_eq_zero_iff K q 3).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have n48 : (48:K)≠0 := by
    rw [show (48:K)=2^4*3 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ two) three
  obtain ⟨a,b,c⟩ := VariableOrbitRoomCubicDegree.good hw big degree size
  have nd := (VariableOrbitRankInfinityPoint.nz two a b c g).1
  have nz := VariableOrbitRoomCubicLeading.nonzero hw big large degree size (J_pow hg nd)
  rw [profile,transport,VariableOrbitRoomCubicVector.first (by omega : 0<g),H,last]
  exact mul_ne_zero (pow_ne_zero _ nγ) (mul_ne_zero two
    (div_ne_zero (mul_ne_zero (center_ne hg nd) nz) n48))

#print axioms first

end
end Proofs.Beal.VariableOrbitRoomCubicFirst
