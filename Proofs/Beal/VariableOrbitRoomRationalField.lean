module

public import Proofs.Beal.VariableWitt
public import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Tactic

/-! # Rational residue characters over the prime field -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomRationalField
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open VariableWitt
variable {N q : ℕ} [Fact q.Prime] {K : Type*} [Field K] [CharP K q] [Finite K]
local notation "D" => DirichletCharacter (W q K) N
local notation "U" => (ZMod N)ˣ

/-- Each nonzero residue of the character is fixed by prime Frobenius. -/
def Rational (χ : D) : Prop :=
  ∀ u : U, (ρ q K (χ (u:ZMod N)))^q = ρ q K (χ (u:ZMod N))

/-- Compatibility at every unit, in the residue field of the Witt ring. -/
def Realizes (χ : D) (ψ : U →* (ZMod q)ˣ) : Prop :=
  ∀ u : U, ZMod.castHom dvd_rfl K (ψ u:ZMod q) = ρ q K (χ (u:ZMod N))

omit [Finite K] in
theorem realize (χ : D) (rat : Rational χ) :
    ∃ ψ : U →* (ZMod q)ˣ, Realizes χ ψ := by
  let ι : ZMod q →+* K := ZMod.castHom dvd_rfl K
  have inside (u : U) : ∃ c : ZMod q, ι c = ρ q K (χ (u:ZMod N)) := by
    have mem := (Subfield.mem_bot_iff_pow_eq_self K q).mpr (rat u)
    rw [← ZMod.fieldRange_castHom_eq_bot q] at mem
    exact mem
  choose f hf using inside
  let ψ : U →* ZMod q := {
    toFun := f
    map_one' := ι.injective (by rw [hf,Units.val_one,map_one,map_one,map_one])
    map_mul' := by
      intro u v
      apply ι.injective
      rw [map_mul,hf,hf,hf,Units.val_mul,map_mul,map_mul]
  }
  exact ⟨ψ.toHomUnits,hf⟩

omit [Finite K] in
theorem iff_exists (χ : D) : Rational χ ↔ ∃! ψ : U →* (ZMod q)ˣ, Realizes χ ψ := by
  constructor
  · intro rat
    obtain ⟨ψ,eq⟩ := realize χ rat
    refine ⟨ψ,eq,?_⟩
    intro ψ' eq'
    apply MonoidHom.ext
    intro u
    apply Units.ext
    exact (ZMod.castHom dvd_rfl K).injective ((eq' u).trans (eq u).symm)
  · rintro ⟨ψ,eq,_⟩ u
    rw [← eq u,← map_pow,ZMod.pow_card]

#print axioms realize
#print axioms iff_exists

end
end Proofs.Beal.VariableOrbitRoomRationalField
