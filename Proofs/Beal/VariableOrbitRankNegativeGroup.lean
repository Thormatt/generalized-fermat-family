module

public import Proofs.Beal.VariableOrbitRankRationalRestrict
public import Proofs.Beal.VariableOrbitProjectTwistField
import Mathlib.Tactic

/-! # Negative classes on a twist with a fixed branch parameter -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankNegativeGroup
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open NumberField VariableCover VariableLocalization
open VariableAwayFields (xi xi_primitive)
open VariableOrbitRayTame (gal)
open VariableSplitThirdChain (D)
open VariableSplitSigned (signedCharacter)
open VariableOrbitProjectKernel (Cyclic norm)
open VariableOrbitRankRationalRestrict (restrict preserves)
open VariableOrbitProjectTwistGlobal (semiconj)

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [ho : Fact (Odd q)]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : VariableAwayFields.Range p q)
    {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    {β : E} [IsDedekindDomain (Cover q (β^2))] (ne : β≠0)
    (hj : VariableAwayFields.j E h β = β) (hs : gal h E gen β = β)
local notation "θ" => RingEquiv.toRingHom (VariableAwayFields.j E h)
local notation "σ₀" => RingEquiv.toRingHom (AlgEquiv.toRingEquiv (gal h E gen))
local notation "ρ₀" => rotateClass (d:=β^2) (xi E h) (IsPrimitiveRoot.pow_eq_one (xi_primitive E h))
local notation "A" => ClassGroup (Cover q (β^2))

theorem square {K : Type*} [Field K] (s : K →+* K) {x : K} (e : s x=x) :
    s (x^2)=x^2 := by rw [map_pow,e]

def theta : A →* A := classMap q θ (square θ hj)
def tame : A →* A := classMap q σ₀ (square σ₀ hs)
def core := (norm (theta E h hj) 2).ker

def source := core E h hj ⊓ (tame E h gen hs).eqLocus (MonoidHom.id A)
def inc : source E h gen hj hs →* core E h hj := Subgroup.inclusion inf_le_left

omit ho in
theorem signed_rotation : Function.Commute ρ₀ (theta E h hj) :=
  fun x => (rotate_commutes q θ (square θ hj) (xi E h) (xi_primitive E h).pow_eq_one
    (xi E h) (xi_primitive E h).pow_eq_one
    (VariableAwayFields.j_xi E h (xi_primitive E h).pow_eq_one) x).symm

omit ho in
theorem actions : Function.Commute (tame E h gen hs) (theta E h hj) :=
  semiconj (square σ₀ hs) (square θ hj) (square θ hj)
    (fun x => (VariableOrbitRayTame.commute h gen E x).symm)

def rotation : core E h hj →* core E h hj :=
  restrict _ ρ₀ (preserves (signed_rotation E h hj) 2)

def sigma : core E h hj →* core E h hj :=
  restrict _ (tame E h gen hs) (preserves (actions E h gen hj hs) 2)

def chi : core E h hj →* PowerClasses q E :=
  (signedCharacter q (β:=β) rfl ne).comp (core E h hj).subtype

include ne in
theorem negative : Cyclic q 2 ρ₀ (theta E h hj) :=
  VariableOrbitProjectCover.cyclic θ (square θ hj) rfl ne _ (xi_primitive E h)
    hj (VariableAwayFields.j_xi E h (xi_primitive E h).pow_eq_one)
    ho.out.coprime_two_right (VariableOrbitRaySigned.involutive E h)

omit ho in
theorem fixed_source (x : source E h gen hj hs) :
    sigma E h gen hj hs (inc E h gen hj hs x) = inc E h gen hj hs x :=
  Subtype.ext x.property.2

omit ho in
theorem full (z : core E h hj) (e : sigma E h gen hj hs z = z) :
    ∃ x, z = inc E h gen hj hs x :=
  ⟨⟨z.val,z.property,congrArg Subtype.val e⟩,rfl⟩

include ne in
theorem projected {P : A} (e : tame E h gen hs P=P) :
    P / theta E h hj P ∈ source E h gen hj hs := by
  refine ⟨(negative E h ne hj).project P,?_⟩
  change tame E h gen hs _ = P / theta E h hj P
  rw [map_div,actions E h gen hj hs P,e]

#print axioms signed_rotation
#print axioms actions
#print axioms negative
#print axioms fixed_source
#print axioms full
#print axioms projected

end
end Proofs.Beal.VariableOrbitRankNegativeGroup
