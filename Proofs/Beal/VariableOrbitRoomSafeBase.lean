module

public import Proofs.Beal.VariableOrbitRoomSafePure
public import Proofs.Beal.VariableOrbitRoomSafeMoment
import Mathlib.Tactic

/-! # A positive even weight is necessary for any residue zero -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomSafeBase
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableAwayFields (Range exponent residue_square)
open VariableOrbitRankArithmetic (Preliminary)
open VariableOrbitCMKernel (kernel x delta)
open VariableOrbitCompositeProjection (pair spec)
open VariableOrbitCMLineQuadratic (lift)
open VariableOrbitCMWeightIndex (right right_neg)
open VariableWitt (W ρ)
open scoped Classical
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (h : Range p q)
    {K : Type*} [Field K] [CharP K q]
local notation "N" => (p*q)
local notation "U" => (ZMod (p*q))ˣ
local notation "P" => (ZMod p)ˣ
local notation "Q" => (ZMod q)ˣ
local notation "D" => DirichletCharacter (W q K) N
local notation "ι" => ZMod.castHom (dvd_refl q) K
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 220000

open VariableOrbitRoomSafeSplit (value)
open VariableOrbitCMFloor (t)
variable (η : (ZMod (p*q))ˣ →* K) (φ : (ZMod p)ˣ →* K)
variable {j : ℕ}

variable (ev : ∀ a : (ZMod p)ˣ, ∀ b : (ZMod q)ˣ, η (pair h.ne.symm (a,b)) =
  φ a * ZMod.castHom (dvd_refl q) K (b:ZMod q)^j)

omit hq in
theorem unit : (q:K)-1 ≠ 0 := by
  rw [CharP.cast_eq_zero K q,zero_sub]
  exact neg_ne_zero.mpr one_ne_zero

include ev in
theorem positive (a : Preliminary p q) (neg : φ (-1) = -1) (zero : value η (x p q) = 0) :
    0<j := by
  by_contra! bad
  have e : j=0 := by omega
  simp only [e,pow_zero,mul_one] at ev
  rw [VariableOrbitRoomSafePure.evaluate h η φ ev] at zero
  exact mul_ne_zero (unit (K:=K) (q:=q)) (VariableOrbitRoomSafeMoment.nonzero φ a neg) zero

#print axioms unit
#print axioms positive

end
end Proofs.Beal.VariableOrbitRoomSafeBase
