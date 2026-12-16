module

public import Proofs.Beal.VariableOrbitRankPositiveData
public import Proofs.Beal.VariableOrbitRankNegativeRead
import Mathlib.Tactic

/-! # Signed readings of invariant classes modulo the local branch characters -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankPositiveRead
noncomputable section
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open NumberField VariableCover VariableLocalization
open VariableAwayFields (xi xi_primitive)
open VariableOrbitRayTame (gal)
open VariableSplitThirdChain (D)
open VariableSplitSigned (signedCharacter)
open VariableAmbient VariableWitt
open VariableOrbitRayTraceBranch (small)
open VariableOrbitWittInclude (ext)
open VariableOrbitRankQuotient (ModOut proj)
open VariableOrbitRankPositiveGroup
open VariableOrbitRankNegativePlaces
open VariableOrbitRankNegativeDivision (Virtuality)
open VariableOrbitRankRationalRestrict (Reduced)
open VariableOrbitRankEligible (Data)
open VariableOrbitRankGlobal (Division)

open VariableOrbitRankPositiveData
open VariableOrbitRankFiltration (W)

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [ho : Fact (Odd q)]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {K M : Type} [Field K] [Finite K] [CharP K q] {w : K}
    [Field M] [Finite M] [CharP M q]
    (h : VariableAwayFields.Range p q) (hw : IsPrimitiveRoot w p)
    (i : K →+* M)
local notation "U" => (ZMod p)ˣ
variable {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    {β : E} [IsDedekindDomain (Cover q (β^2))] (ne : β≠0)
    (hj : VariableAwayFields.j E h β = -β) (hs : gal h E gen β = β)
local notation "θ" => RingEquiv.toRingHom (VariableAwayFields.j E h)
local notation "σ₀" => RingEquiv.toRingHom (AlgEquiv.toRingEquiv (gal h E gen))
local notation "ρ₀" => rotateClass (d:=β^2) (xi E h) (IsPrimitiveRoot.pow_eq_one (xi_primitive E h))
local notation "A" => ClassGroup (Cover q (β^2))

variable [∀ t : (ZMod p)ˣ, IsDedekindDomain (Cover q ((f E h hw i t β)^2))]
local notation "f₀" => f E h hw i
local notation "br" => branch E h hw i (β:=β)
local notation "χ₁" => char E h hw i ne


abbrev read := VariableOrbitRankNegativeRead.read E h hw i ne

omit [IsDedekindDomain (Cover q (β^2))] in
theorem apply_proj (y : ∀ t, Fiber E h hw i (β:=β) t) :
    read E h hw i ne (fun t => proj (br t) (y t)) =
      (fun t => proj (χ₁ t (br t)) (χ₁ t (y t))) := rfl

omit [IsDedekindDomain (Cover q (β^2))] in
theorem ann (y : L E h hw i (β:=β)) : read E h hw i ne y ^ q = 1 :=
  VariableOrbitRankNegativeRead.ann E h hw i ne y

theorem zero {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
    [IsCMField B] {v : B} (hv : IsPrimitiveRoot v p)
    (base : VariableQuotient.NoInvertedClasses q B) (virt : Virtuality E h ne)
    (x : source E h gen hj hs) :
    read E h hw i ne ((data E h hw i gen ne hj hs).loc x) = 1 := by
  funext t
  change proj (χ₁ t (br t)) (χ₁ t (place E h hw i hj t (inc E h gen hj hs x))) = 1
  rw [← character E h hw i ne hj,VariableOrbitRankPositiveDivision.zero E h gen ne hj hs hv base virt x,
    map_one,map_one]

theorem member {m : ℕ} (x : source E h gen hj hs) (y : ∀ t, Fiber E h hw i (β:=β) t)
    (eq : ∀ t, specialize E h hw i t x.val = (y t)^(q^m)) :
    (fun t => proj (χ₁ t (br t)) (χ₁ t (y t))) ∈
      VariableOrbitRankFiltration.W q (data E h hw i gen ne hj hs).loc (read E h hw i ne) m := by
  refine ⟨x,fun t => proj (br t) (y t),rfl,?_⟩
  funext t
  change proj (br t) (specialize E h hw i t x.val) = (proj (br t) (y t)) ^ (q^m)
  rw [eq,map_pow]

#print axioms apply_proj
#print axioms ann
#print axioms zero
#print axioms member

end
end Proofs.Beal.VariableOrbitRankPositiveRead
