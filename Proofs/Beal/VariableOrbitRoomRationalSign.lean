module

public import Proofs.Beal.VariableOrbitRoomRationalZero
public import Proofs.Beal.VariableOrbitCMWeightIndex
public import Proofs.Beal.VariableOrbitRankArithmetic
import Mathlib.Tactic

/-! # Legendre restriction and the even exponent for a rational singular character -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomRationalSign
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open VariableWitt
open VariableAwayFields (exponent)
open VariableOrbitRoomRationalField (Rational Realizes)
open VariableOrbitRoomRationalZero (singular)
open VariableOrbitRoomSplitProduct (eig)
open VariableOrbitCMLine (zero)
open VariableOrbitCMKernel (kernel)
open VariableOrbitCMWeightIndex (right)
open VariableOrbitRankArithmetic (Preliminary)

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {K : Type*} [Field K] [CharP K q] [Finite K]
local notation "U" => (ZMod (p*q))ˣ
variable (a : Preliminary p q) (gcd : Nat.gcd (p-1) (q-1) = 2)
    (χ : DirichletCharacter (W q K) (p*q))
    (rat : Rational χ) (dv : (q:W q K) ∣ eig (kernel a.h) χ)

include rat dv

theorem signs :
    ∃ ψ : U →* (ZMod q)ˣ, Realizes χ ψ ∧ zero (kernel a.h) ψ ∧
      ψ (-1) = -1 ∧ ψ (-exponent a.h) = 1 ∧ ψ (exponent a.h) = -1 ∧
      ∃ j : ℕ, Even j ∧ j < q-1 ∧ ∀ v, ψ (right a.h v) = v^j := by
  obtain ⟨ψ,hψ,z⟩ := singular _ χ rat dv
  obtain ⟨s,t,u⟩ := VariableOrbitCMLineSigns.signs a.h a.odd ψ z
  exact ⟨ψ,hψ,z,s,t,u,VariableOrbitCMWeightIndex.pure a.h ψ a.odd z⟩

include gcd

theorem forced :
    ∃ ψ : U →* (ZMod q)ˣ, Realizes χ ψ ∧ zero (kernel a.h) ψ ∧
      ψ (-1) = -1 ∧ ψ (-exponent a.h) = 1 ∧ ψ (exponent a.h) = -1 ∧
      (∀ v : U, ZMod.unitsMap (dvd_mul_left q p) v = 1 →
        (ψ v:ZMod q) = (legendreSym p ((v:ZMod (p*q)).val:ℤ) : ZMod q)) ∧
      ∃ j : ℕ, Even j ∧ j < q-1 ∧ ∀ v, ψ (right a.h v) = v^j := by
  obtain ⟨ψ,hψ,z,s,t,u,r⟩ := signs a χ rat dv
  exact ⟨ψ,hψ,z,s,t,u,(VariableOrbitCMLineQuadratic.forced a.h gcd ψ a.odd z).2,r⟩

/-- The complete residue formula directly in the splitting field. -/
theorem index :
    ∃ j : ℕ, Even j ∧ j < q-1 ∧ ∀ u : U,
      ρ q K (χ (u:ZMod (p*q))) =
        (legendreSym p ((u:ZMod (p*q)).val:ℤ) : K) * ((u:ZMod (p*q)).val:K)^j := by
  obtain ⟨ψ,hψ,z⟩ := singular _ χ rat dv
  obtain ⟨j,ev,lt,hj⟩ := VariableOrbitCMWeightIndex.index a.h gcd ψ a.odd z
  refine ⟨j,ev,lt,fun u => ?_⟩
  rw [← hψ u,hj,map_mul,map_pow,map_intCast,map_natCast]

#print axioms signs
#print axioms forced
#print axioms index

end
end Proofs.Beal.VariableOrbitRoomRationalSign
