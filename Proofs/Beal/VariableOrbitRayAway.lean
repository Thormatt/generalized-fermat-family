module

public import Proofs.Beal.VariableOrbitRayInertia
public import Proofs.Beal.VariableOrbitSevenVirtual
public import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.Tactic

/-! # Kummer extensions attached to signed virtual classes are unramified away from q -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayAway
open NumberField IsDedekindDomain VariableCover VariableLocalization VariableCusp
open VariableExclusion (powerClass)
open VariableSplitTameSign (Virtual)
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6700

variable {q : ℕ} [Fact q.Prime] {E L : Type*} [Field E] [Field L]
    [NumberField E] [NumberField L] [Algebra E L] [IsGalois E L]
    {w : Eˣ} (deg : Module.finrank E L=q) (live : powerClass q w≠1)
    (kill : powerMap q (algebraMap E L) (powerClass q w)=1)
include deg live kill

theorem at_place (Q : HeightOneSpectrum (𝓞 L)) (away : (q:𝓞 L) ∉ Q.asIdeal)
    (ord : (q:ℤ) ∣ WithZero.log ((Q.under (𝓞 E)).valuation E (w:E))) :
    Algebra.IsUnramifiedAt (𝓞 E) Q.asIdeal := by
  change powerClass q (Units.map (algebraMap E L).toMonoidHom w) = 1 at kill
  obtain ⟨α,root⟩ := (VariableDetection.trivial_iff q _).mp kill
  have hov : Q.asIdeal.LiesOver (Q.under (𝓞 E)).asIdeal := Ideal.over_under (A:=𝓞 E) Q.asIdeal
  have hu := VariableOrbitRayInertia.inertia Q deg (Q.under (𝓞 E)) away live ord
    (show α^q=algebraMap E L (w:E) from root.symm)
  let _ : IsGaloisGroup Gal(L/E) (𝓞 E) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing _ _ _ E L
  let v := Q.under (𝓞 E)
  apply Ideal.ramificationIdx_eq_one_iff.mp
  rw [←Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal Q.asIdeal Gal(L/E),
    ←Ideal.card_inertia_eq_ramificationIdxIn (G:=Gal(L/E)) v.asIdeal Q.asIdeal,hu]
  simp

theorem unramified (ord : ∀ v : HeightOneSpectrum (𝓞 E), (q:𝓞 E) ∉ v.asIdeal →
    (q:ℤ) ∣ WithZero.log (v.valuation E (w:E)))
    (Q : HeightOneSpectrum (𝓞 L)) (away : (q:𝓞 L) ∉ Q.asIdeal) :
    Algebra.IsUnramifiedAt (𝓞 E) Q.asIdeal := by
  apply at_place deg live kill Q away
  apply ord
  have hov : Q.asIdeal.LiesOver (Q.under (𝓞 E)).asIdeal := Ideal.over_under (A:=𝓞 E) Q.asIdeal
  rw [Ideal.mem_of_liesOver Q.asIdeal (Q.under (𝓞 E)).asIdeal,map_natCast]
  exact away

theorem all_orders (ord : ∀ v : HeightOneSpectrum (𝓞 E),
    (q:ℤ) ∣ WithZero.log (v.valuation E (w:E)))
    (Q : HeightOneSpectrum (𝓞 L)) (away : (q:𝓞 L) ∉ Q.asIdeal) :
    Algebra.IsUnramifiedAt (𝓞 E) Q.asIdeal :=
  at_place deg live kill Q away (ord _)

theorem signed {p : ℕ} [Fact p.Prime] [IsCyclotomicExtension {p*q} ℚ E] {z ξ : E}
    (odd : Odd p) (hz : IsPrimitiveRoot z p) (hξ : IsPrimitiveRoot ξ q)
    (j : E ≃+* E) (fix : j ξ=ξ) (br : Branch)
    (virt : Virtual q (2*VariableOrbitSevenVirtual.beta p q z br) (powerClass q w))
    (inv : j (w:E)=(w:E)⁻¹)
    (Q : HeightOneSpectrum (𝓞 L)) (away : (q:𝓞 L) ∉ Q.asIdeal) :
    Algebra.IsUnramifiedAt (𝓞 E) Q.asIdeal :=
  all_orders deg live kill (VariableOrbitSevenVirtual.orders odd hz hξ j fix br virt rfl inv)
    Q away

#print axioms at_place
#print axioms unramified
#print axioms all_orders
#print axioms signed
end
end Proofs.Beal.VariableOrbitRayAway
