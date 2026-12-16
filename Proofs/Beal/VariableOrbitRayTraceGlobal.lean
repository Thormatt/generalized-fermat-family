module

public import Proofs.Beal.VariableOrbitRayTraceModel
public import Proofs.Beal.VariableOrbitRayTraceArtin
public import Proofs.Beal.VariableOrbitRayAway
import Mathlib.Tactic

/-! # The arithmetic weight condition over an arbitrary finite residue field -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayTraceGlobal
open NumberField IsDedekindDomain VariableAmbient VariableCover VariableLocalization
open VariableExclusion (powerClass)
open VariableOrbitRayResidue (prime red)
open VariableOrbitRayTraceRow (Principal)
open VariableOrbitRayTraceModel (Weighted)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {E : Type} [Field E] [NumberField E] {z x : 𝓞 E}
    {K : Type*} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K]
    {w : K} (g : (ZMod p)ˣ → E →+* T q K)
    (hz : IsPrimitiveRoot z p) (hx : IsPrimitiveRoot x q) (hw : IsPrimitiveRoot w p)
    (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
    (root : ∀ d, g d (x:E)=ξ q K) (place : ∀ d, red (g d) z=w^(d:ZMod p).val)
    {M : Type*} [Field M] [Finite M] [CharP M q] (i : K →+* M)
    (dim : Module.finrank ℤ (𝓞 E) = (p-1)*(q-1))
    (recip : Principal p (Module.finrank (ZMod q) K) E)

include hx hw ord root place dim

/-- The full list of embeddings covers q even though primes can repeat. -/
theorem cover (Y : HeightOneSpectrum (𝓞 E)) (mem : (q:𝓞 E) ∈ Y.asIdeal) :
    Y ∈ Set.range (fun d => prime (g d)) := by
  obtain ⟨r,count,sep,_⟩ :=
    VariableOrbitRayExtensionPrimes.representatives Module.finrank_pos ord
  obtain ⟨_,hit⟩ := VariableOrbitRayExtensionPrimes.cover (fun a => g (r a)) r hw
    VariableOrbitRayTrace.size ord (fun a => place (r a)) count sep dim hx (fun a => root (r a))
  obtain ⟨a,eq⟩ := hit Y mem
  exact ⟨r a,eq⟩

include hz recip

set_option maxHeartbeats 2200000 in
theorem weighted {v : Eˣ} (live : powerClass q v≠1)
    (orders : ∀ Y : HeightOneSpectrum (𝓞 E), (q:𝓞 E) ∉ Y.asIdeal →
      (q:ℤ) ∣ WithZero.log (Y.valuation E (v:E))) :
    Weighted i g (powerClass q v) := by
  intro L _ _ _ τ F h deg nt killed sq move
  let _ : FiniteDimensional E L := Module.finite_of_finrank_pos (deg.symm ▸ hq.out).pos
  obtain ⟨ab,order⟩ := VariableOrbitRayCyclic.abelian deg τ nt
  let _ : IsAbelianGalois E L := ab
  have away := VariableOrbitRayAway.unramified deg live killed orders
  have unram := VariableOrbitRayExtensionIndex.everywhere i g F sq root
    (cover g hx hw ord root place dim) away
  refine VariableOrbitRayTraceArtin.artin g hz hx hw VariableOrbitRayTrace.size ord root place
    dim recip L (fun d => prime (F d))
    (fun d => VariableOrbitRayExtensionIndex.over_prime (g d) (F d) i (sq d))
    unram τ order h (fun d => ?_)
  have prim : IsPrimitiveRoot (red (g d) z) p := by
    rw [place]
    exact hw.pow_of_coprime _ (ZMod.val_coe_unit_coprime d)
  exact VariableOrbitRayExtensionFrob.eq (g d) (F d) i (sq d) (root d)
    VariableOrbitRayTrace.size ord prim τ (h d) (move d)

#print axioms cover
#print axioms weighted
end
end Proofs.Beal.VariableOrbitRayTraceGlobal
