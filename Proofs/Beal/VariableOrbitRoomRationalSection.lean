module

public import Proofs.Beal.VariableOrbitRoomRationalLift
import Mathlib.Tactic

/-! # Lifting prime-field characters to the Witt splitting ring -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomRationalSection
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open VariableWitt
variable {N q : ℕ} [Fact q.Prime] {K : Type*} [Field K] [CharP K q]
local notation "D" => DirichletCharacter (W q K) N
local notation "U" => (ZMod N)ˣ

open VariableOrbitRoomRationalField (Rational Realizes realize)
set_option synthInstance.maxHeartbeats 200000

variable (K)

/-- Lift the prime-field values on units and extend by zero to nonunits. -/
def up (ψ : U →* (ZMod q)ˣ) : D :=
  MulChar.ofUnitHom ((Units.map ((WittVector.teichmuller q).comp
    (ZMod.castHom dvd_rfl K).toMonoidHom)).comp ψ)

theorem value (ψ : U →* (ZMod q)ˣ) (u : U) :
    up K ψ (u:ZMod N) = liftRoot q (ZMod.castHom dvd_rfl K (ψ u:ZMod q)) := by
  rw [up,MulChar.ofUnitHom_coe]
  rfl

theorem realizes (ψ : U →* (ZMod q)ˣ) : Realizes (up K ψ) ψ := by
  intro u
  rw [value,residue_liftRoot]

theorem rational (ψ : U →* (ZMod q)ˣ) : Rational (up K ψ) := by
  intro u
  rw [← realizes K ψ u,←map_pow,ZMod.pow_card]

theorem injective : Function.Injective (up (N:=N) (q:=q) K) := by
  intro ψ ψ' eq
  apply MonoidHom.ext
  intro u
  apply Units.ext
  apply (ZMod.castHom dvd_rfl K).injective
  rw [realizes K ψ u, realizes K ψ' u, eq]

variable {K} [NeZero N]

theorem unique (good : ¬q ∣ N.totient) (χ : D) (ψ : U →* (ZMod q)ˣ) (eq : Realizes χ ψ) :
    up K ψ = χ :=
  VariableOrbitRoomRationalLift.unique good fun u => ((realizes K ψ u).symm.trans (eq u))

theorem onto (good : ¬q ∣ N.totient) (χ : D) (rat : Rational χ) :
    ∃ ψ : U →* (ZMod q)ˣ, up K ψ = χ := by
  obtain ⟨ψ,hψ⟩ := realize χ rat
  exact ⟨ψ,unique good χ ψ hψ⟩

theorem section_iff (good : ¬q ∣ N.totient) (χ : D) :
    Rational χ ↔ ∃! ψ : U →* (ZMod q)ˣ, up K ψ = χ := by
  constructor
  · intro rat
    obtain ⟨ψ,h⟩ := onto good χ rat
    exact ⟨ψ,h,fun ψ' eq => injective K (eq.trans h.symm)⟩
  · rintro ⟨ψ,rfl,_⟩
    exact rational K ψ

#print axioms value
#print axioms realizes
#print axioms rational
#print axioms injective
#print axioms unique
#print axioms onto
#print axioms section_iff

end
end Proofs.Beal.VariableOrbitRoomRationalSection
