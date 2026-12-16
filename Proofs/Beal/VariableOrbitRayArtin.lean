module

public import Proofs.Beal.VariableOrbitRayPrincipal
public import Proofs.Beal.VariableOrbitGaussDivisor
public import Proofs.Beal.VariableOrbitGaussSupport
public import Proofs.Beal.VariableOrbitGaussResidue
public import Proofs.Beal.VariableOrbitRayPrimes
import Mathlib.Tactic

/-! # Realize the complete family of weighted relations with principal Gauss divisors -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayArtin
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

include root place hz hx hw dv

theorem divisor (b : I) :
    ∃ y : 𝓞 E, y≠0 ∧ y ∣ (q:𝓞 E) ∧ ∀ d : I,
    multiplicity (prime (g (b*d))).asIdeal (Ideal.span {y}) = (d:P).val*((q-1)/p) := by
  obtain ⟨c,nc,fixed,res⟩ := VariableOrbitGaussResidue.character hz hw dv b
  have sup := VariableOrbitGaussSupport.support hx nc
  refine ⟨G q (fun u => (c u:𝓞 E)) x,ne_zero_of_dvd_ne_zero (Nat.cast_ne_zero.mpr hq.out.ne_zero) sup,
    sup,fun d => ?_⟩
  exact VariableOrbitGaussDivisor.split _ (red (g (b*d))) (mem _)
    (VariableOrbitRayRamification.first _ x (root _)) hx.pow_eq_one fixed dv
    (d:P).val_lt (res d _ (place _))

theorem artin (recip : Principal p E) (L : Type) [Field L] [NumberField L]
    [Algebra E L] [FiniteDimensional E L] [IsAbelianGalois E L]
    (W : I → HeightOneSpectrum (𝓞 L)) (lies : ∀ d, (W d).asIdeal.LiesOver (prime (g d)).asIdeal)
    (unram : ∀ Z : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 E) Z.asIdeal)
    (inj : Function.Injective (fun d => prime (g d)))
    (cover : ∀ Y : HeightOneSpectrum (𝓞 E), (q:𝓞 E) ∈ Y.asIdeal →
      Y ∈ Set.range (fun d => prime (g d)))
    (τ : Gal(L/E)) (ord : orderOf τ=q) (h : I → ℕ)
    (frob : ∀ d, arithFrobAt (S:=𝓞 L) (𝓞 E) Gal(L/E) (W d).asIdeal=τ^(h d)) :
    Relations (extend q h) := by
  apply VariableOrbitRayPrincipal.relations τ ord dv
  intro b
  obtain ⟨y,ny,sup,mult⟩ := divisor g hz hx hw dv root place b
  have hit : ∀ Y : HeightOneSpectrum (𝓞 E), y ∈ Y.asIdeal →
      Y ∈ Set.range (fun d => prime (g (b*d))) := by
    intro Y hY
    obtain ⟨d,rfl⟩ := cover Y (Y.asIdeal.mem_of_dvd sup hY)
    exact ⟨b⁻¹*d,by simp only [mul_inv_cancel_left]⟩
  have rel := recip L (fun d => prime (g (b*d))) (fun d => W (b*d)) y ny unram
    (fun _ _ eq => mul_left_cancel (inj eq)) (fun d => lies (b*d)) hit
  simpa only [frob,mult] using rel

#print axioms divisor
#print axioms artin

end
end Proofs.Beal.VariableOrbitRayArtin
