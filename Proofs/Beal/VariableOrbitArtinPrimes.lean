module

public import Proofs.Beal.VariableOrbitArtinClass
import Mathlib.Tactic

/-! # Move an integral prime and a chosen prime above it -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitArtinPrimes
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField IsDedekindDomain
variable {E L : Type} [Field E] [Field L]
local notation "PE" => HeightOneSpectrum (𝓞 E)
local notation "PL" => HeightOneSpectrum (𝓞 L)
variable (σ : E ≃+* E) (ρ : L ≃+* L)
local notation "s" => RingOfIntegers.mapRingEquiv σ
local notation "r" => RingOfIntegers.mapRingEquiv ρ

def move (P : PE) : PE :=
  ⟨P.asIdeal.map s, Ideal.map_isPrime_of_equiv s,
    mt (Ideal.map_eq_bot_iff_of_injective (s).injective).mp P.ne_bot⟩

theorem mem (P : PE) (x : 𝓞 E) : s x ∈ (move σ P).asIdeal ↔ x∈P.asIdeal := by
  change _ ∈ P.asIdeal.map s ↔ _
  rw [Ideal.mem_map_iff_of_surjective s (s).surjective]
  exact ⟨fun ⟨_,h,e⟩ => (s).injective e ▸ h,fun h => ⟨x,h,rfl⟩⟩

theorem size (P : PE) :
    Nat.card (𝓞 E ⧸ (move σ P).asIdeal)=Nat.card (𝓞 E ⧸ P.asIdeal) :=
  (Nat.card_congr (Ideal.quotientEquiv P.asIdeal (move σ P).asIdeal s rfl).toEquiv).symm

variable [Algebra E L] (compat : ∀ x, ρ (algebraMap E L x)=algebraMap E L (σ x))
include compat

theorem liesOver {P : PE} {Q : PL} (lies : Q.asIdeal.LiesOver P.asIdeal) :
    (move ρ Q).asIdeal.LiesOver (move σ P).asIdeal := by
  constructor
  ext x
  obtain ⟨y,rfl⟩ := (s).surjective x
  have commute : r (algebraMap (𝓞 E) (𝓞 L) y) = algebraMap (𝓞 E) (𝓞 L) (s y) :=
    RingOfIntegers.ext (compat y)
  rw [mem,Ideal.under_def,Ideal.mem_comap,←commute,mem,lies.over,Ideal.under_def,Ideal.mem_comap]

#print axioms mem
#print axioms size
#print axioms liesOver

end
end Proofs.Beal.VariableOrbitArtinPrimes
