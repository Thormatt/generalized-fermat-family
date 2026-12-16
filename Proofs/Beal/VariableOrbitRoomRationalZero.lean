module

public import Proofs.Beal.VariableOrbitRoomRationalField
public import Proofs.Beal.VariableOrbitRoomSplitProduct
public import Proofs.Beal.VariableOrbitCMLine
import Mathlib.Tactic

/-! # The first singular congruence for rational residue characters -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomRationalZero
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open VariableWitt
variable {N q : ℕ} [Fact q.Prime] {K : Type*} [Field K] [CharP K q] [Finite K]
local notation "D" => DirichletCharacter (W q K) N
local notation "U" => (ZMod N)ˣ

open VariableOrbitRoomRationalField (Rational Realizes realize)
open VariableOrbitRoomSplitProduct (eig)
open VariableOrbitCMLine (zero)

variable [NeZero N] (t : (ZMod N)ˣ → ℤ) (χ : DirichletCharacter (W q K) N)

theorem iff_zero (ψ : U →* (ZMod q)ˣ) (eq : Realizes χ ψ) :
    (q:W q K) ∣ eig t χ ↔ zero t ψ := by
  let ι : ZMod q →+* K := ZMod.castHom dvd_rfl K
  have e : ι (∑ u : U, (t u:ZMod q) * (ψ u:ZMod q)) = ρ q K (eig t χ) := by
    simp only [eig,map_sum,map_mul,map_intCast]
    exact Finset.sum_congr rfl (fun u _ => congrArg ((t u:K) * ·) (eq u))
  rw [← VariableWitt.kernel,← e, map_eq_zero_iff _ ι.injective]
  rfl

theorem singular (rat : Rational χ) (dv : (q:W q K) ∣ eig t χ) :
    ∃ ψ : U →* (ZMod q)ˣ, Realizes χ ψ ∧ zero t ψ := by
  obtain ⟨ψ,eq⟩ := realize χ rat
  exact ⟨ψ,eq,(iff_zero t χ ψ eq).mp dv⟩

theorem iff_singular (rat : Rational χ) :
    (q:W q K) ∣ eig t χ ↔ ∃ ψ : U →* (ZMod q)ˣ, Realizes χ ψ ∧ zero t ψ :=
  ⟨singular t χ rat,fun ⟨ψ,eq,hz⟩ => (iff_zero t χ ψ eq).mpr hz⟩

#print axioms iff_zero
#print axioms singular
#print axioms iff_singular

end
end Proofs.Beal.VariableOrbitRoomRationalZero
