module

public import Proofs.Beal.VariableOrbitRoomSafeBase
public import Proofs.Beal.VariableOrbitRoomSafeCarry
import Mathlib.Tactic

/-! # There is a mixed Bernoulli zero for every residual singular character -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomSafeVanish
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
open VariableOrbitRoomSafeSplit (residue value)
open VariableOrbitRoomSplitProduct (eig)
open VariableOrbitUniversalRows (partialSum)
open VariableOrbitGeneralIntervals (index)
variable (a : Preliminary p q)

theorem mixed [Finite K] (χ : D) (z : (q:W q K) ∣ eig (kernel a.h) χ) :
    let φ := (residue χ).comp (lift a.h)
    φ (-1) = -1 ∧ ∃ j : ℕ, Even j ∧ 0<j ∧ j<q-1 ∧
      (∀ u : P, ∀ v : Q, residue χ (pair a.h.ne.symm (u,v)) =
          φ u * ι (v:ZMod q)^j) ∧
      ∑ u : P, ι (partialSum q j (index q u)) * φ u = 0 := by
  have zero := (VariableOrbitRoomSafeSplit.singular χ _).mp z
  obtain ⟨sg,van,j,ev,hi,hj⟩ := VariableOrbitRoomSafeWeight.data a.h _ a.odd zero
  have lo := VariableOrbitRoomSafeBase.positive a.h _ _ hj a sg van
  rw [VariableOrbitRoomSafeMixed.mixed a.h _ _ hj lo hi] at van
  refine ⟨sg,j,ev,lo,hi,hj,VariableOrbitRoomSafeCarry.vanish a.h _ _ hj lo hi sg a.odd ?_⟩
  exact (mul_eq_zero.mp van).resolve_left (VariableOrbitRoomSafeBase.unit (K:=K) (q:=q))

#print axioms mixed

end
end Proofs.Beal.VariableOrbitRoomSafeVanish
