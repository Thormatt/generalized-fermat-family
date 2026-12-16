module

public import Proofs.Beal.VariableOrbitCompositeProjection
public import Proofs.Beal.VariableOrbitRayTame
public import Proofs.Beal.VariableOrbitRaySlopeCharacter
import Mathlib.Tactic

/-! # CRT coordinates of the p-involution and tame generator -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCompositeBridge
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField
open VariableOrbitRaySlopeCharacter (aut)
open VariableOrbitCompositeProjection (pair)
open VariableOrbitRayTame (gal)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : VariableAwayFields.Range p q)
    {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))

def generator (gen : IsPrimitiveRoot (g:ZMod q) (q-1)) : (ZMod q)ˣ :=
  Units.mk0 _ (gen.ne_zero (Nat.sub_pos_of_lt hq.out.one_lt).ne')

theorem inversion : aut E (pair h.ne.symm (-1,1))=VariableAwayFields.j E h := by
  have eq : pair h.ne.symm (-1,1) = VariableAwayFields.exponent h := Units.ext rfl
  rw [eq]
  rfl

theorem tame : aut E (pair h.ne.symm (1,generator gen))=(gal h E gen).toRingEquiv := by
  have eq : pair h.ne.symm (1,generator gen)=VariableOrbitRayTame.unit h gen := Units.ext rfl
  rw [eq]
  rfl

#print axioms inversion
#print axioms tame

end
end Proofs.Beal.VariableOrbitCompositeBridge
