module

public import Proofs.Beal.VariableOrbitRankRadical
public import Proofs.Beal.VariableOrbitRankDirect
public import Proofs.Beal.VariableOrbitRayAuxArtin
import Mathlib.Tactic

/-! # The signed locally trivial radical group is bounded by the square of the mixed class count -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankCyclotomic
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField IsDedekindDomain VariableCover VariableLocalization VariableAmbient VariableWitt
open VariableClassAction (action)
open VariableAwayFields (xi xi_primitive)
open VariableOrbitRayTraceBranch (small)
open VariableOrbitWittInclude (ext)
open VariableOrbitProjectZero (Virtual)
open VariableOrbitRankInvolutions (τ)
open VariableOrbitRankSplit (both plus minus direct dual)
open scoped Classical IsMulCommutative
set_option maxHeartbeats 3500000
set_option maxRecDepth 8500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {K M : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    [Field M] [Finite M] [CharP M q]
    (h : VariableAwayFields.Range p q) (hw : IsPrimitiveRoot w p)
    (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
    (i : K →+* M)
local notation "θ" => VariableAwayFields.j E h
local notation "τ₀" => powerMap q (RingEquiv.toRingHom (τ E h))
open VariableOrbitRankRadical (localMap group)
open VariableOrbitRayAuxArtin (Laws)
variable [ho : Fact (Odd q)]
local notation "S" => both (U:=PowerClasses q E) τ₀ (group E h hw i)

def mixed : Set (ClassGroup (𝓞 E)) :=
  direct q (action E θ) (action E (τ E h))

omit [Algebra (ZMod q) K] in
theorem ordinary :
    Nonempty (plus (U:=PowerClasses q E) τ₀ (group E h hw i) ↪ mixed E h) := by
  apply VariableOrbitRankDirect.embed E h
  intro c hc
  obtain ⟨v,neg⟩ := ((VariableOrbitRankRadical.mem E h hw i c).mp hc.1).1
  exact ⟨v,neg,hc.2⟩

include ord in
theorem bound (laws : Laws) :
    Finite S ∧ Nat.card S ≤ Nat.card (mixed E h)^2 := by
  obtain ⟨a,b,c⟩ := VariableOrbitRankInvolutions.classes E h
  have inv := (VariableOrbitRankInvolutions.powers E h).2.1
  have r := VariableOrbitRankRadical.reflected E h hw i laws.detect laws.artin ord
  have card : Nat.card (rootsOfUnity q E)=q := (xi_primitive E h).card_rootsOfUnity
  exact VariableOrbitRankSplit.bound (U:=PowerClasses q E) τ₀ (group E h hw i) ho.out
    VariableKernel.classes_exponent inv card (action E θ) (action E (τ E h))
    a b c (ordinary E h hw i) r

#print axioms ordinary
#print axioms bound

end
end Proofs.Beal.VariableOrbitRankCyclotomic
