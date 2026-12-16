module

public import Proofs.Beal.VariableOrbitRankVirtual
public import Proofs.Beal.VariableOrbitRankInvolutions
public import Proofs.Beal.VariableOrbitRankSign
public import Proofs.Beal.VariableOrbitRankGlobal
import Mathlib.Tactic

/-! # The signed subgroup killed by every place after extending the residue field -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankRadical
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

def localMap : PowerClasses q E →* ((ZMod p)ˣ → PowerClasses q (T q M)) :=
  MonoidHom.pi fun d => powerMap q ((ext q i).comp (small E h hw d))

def group : Subgroup (PowerClasses q E) :=
  VariableOrbitRankVirtual.signed q θ ⊓ (localMap E h hw i).ker

omit [Algebra (ZMod q) K] in
theorem mem (c : PowerClasses q E) : c ∈ group E h hw i ↔
    (Virtual q c ∧ powerMap q (θ).toRingHom c=c⁻¹) ∧ (localMap E h hw i) c=1 := Iff.rfl

theorem reflected (laws : VariableOrbitArtinDetect.Detect)
    (principal : VariableOrbitRayReciprocity.Principal)
    (deg : orderOf (q:ZMod p) = Module.finrank (ZMod q) K) :
    Nonempty (minus (U:=PowerClasses q E) τ₀ (group E h hw i) ↪
      dual (rootsOfUnity q E) (action E θ) (action E (τ E h))) := by
  let S := minus (U:=PowerClasses q E) τ₀ (group E h hw i)
  have hyp (c : S) := (mem E h hw i c).mp c.property.1
  obtain ⟨f,hf⟩ := VariableOrbitRankSelection.selection E h hw deg i principal laws S
    (fun c hc => (hyp ⟨c,hc⟩).1.1) (fun c hc d => congrFun (hyp ⟨c,hc⟩).2 d)
  refine ⟨⟨fun c => ⟨f c,?_,?_⟩,?_⟩⟩
  · exact VariableOrbitRankSign.negative (hf c) θ
      (VariableOrbitRankInvolutions.θ_xi E h) (hyp c).1.2
  · exact VariableOrbitRankSign.positive (hf c) (xi_primitive E h)
      (τ E h) (VariableOrbitRankInvolutions.τ_xi E h) c.property.2
  intro a b e
  exact f.injective (congrArg Subtype.val e)

#print axioms reflected

end
end Proofs.Beal.VariableOrbitRankRadical
