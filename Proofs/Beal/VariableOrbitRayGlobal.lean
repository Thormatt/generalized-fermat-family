module

public import Proofs.Beal.VariableOrbitRayArtin
public import Proofs.Beal.VariableOrbitRayAway
public import Proofs.Beal.VariableOrbitRayUnramified
public import Proofs.Beal.VariableOrbitRayCriterion
import Mathlib.Tactic

/-! # All weighted relations from a single principal reciprocity input -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayGlobal
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField IsDedekindDomain
open scoped IsMulCommutative
open VariableOrbitRayFourier (residue)
open VariableOrbitRayBlock (extend)
open VariableOrbitRayObstruction (Relations)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "I" => (ZMod p)ˣ
open VariableWitt VariableAmbient
open VariableOrbitRayResidue (prime red mem)
open VariableOrbitGaussExpansion (G)
open VariableOrbitRayPrincipal (Principal)
variable {E : Type} [Field E] [NumberField E] {z x : 𝓞 E}
    {w : ZMod q} (g : (ZMod p)ˣ → E →+* T q (ZMod q))
    (hz : IsPrimitiveRoot z p) (hx : IsPrimitiveRoot x q) (hw : IsPrimitiveRoot w p)
    (dv : p ∣ q-1)
    (root : ∀ d, g d (x:E)=ξ q (ZMod q)) (place : ∀ d, red (g d) z=w^(d:ZMod p).val)
open VariableCover VariableLocalization
open VariableExclusion (powerClass)
open VariableOrbitRayCriterion (Weighted)
variable {M : Type*} [Field M] [Finite M] [CharP M q] (i : ZMod q →+* M)
    (dim : Module.finrank ℤ (𝓞 E) = (p-1)*(q-1)) (recip : Principal p E)
include root place hz hx hw dv dim recip

theorem weighted {v : Eˣ} (live : powerClass q v≠1)
    (orders : ∀ Y : HeightOneSpectrum (𝓞 E), (q:𝓞 E) ∉ Y.asIdeal →
      (q:ℤ) ∣ WithZero.log (Y.valuation E (v:E))) :
    Weighted i g (powerClass q v) := by
  intro L _ _ _ τ F h deg nt killed sq move
  let _ : FiniteDimensional E L := Module.finite_of_finrank_pos (deg.symm ▸ hq.out).pos
  obtain ⟨ab,ord⟩ := VariableOrbitRayCyclic.abelian deg τ nt
  let _ : IsAbelianGalois E L := ab
  obtain ⟨inj,cover⟩ := VariableOrbitRayPrimes.cover g hw dim hx root place
  have away := VariableOrbitRayAway.unramified deg live killed orders
  have unram := VariableOrbitRayUnramified.everywhere i g F sq root cover away
  exact VariableOrbitRayArtin.artin g hz hx hw dv root place recip L
    (fun d => prime (F d)) (fun d => VariableOrbitRayCard.over_prime (g d) (F d) i (sq d))
    unram inj cover τ ord h (fun d => VariableOrbitRayFrobenius.eq (g d) (F d) i (sq d)
      (root d) τ (h d) (move d))

#print axioms weighted

end
end Proofs.Beal.VariableOrbitRayGlobal
