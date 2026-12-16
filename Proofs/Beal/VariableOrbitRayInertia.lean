module

public import Proofs.Beal.VariableOrbitRayNormalize
import Mathlib.Tactic

/-! # Inertia fixes Kummer radicals away from the exponent

A locally normalized radical is a unit. The multiplier of an inertia
element is a q-th root of unity congruent to one, so is one away from q.
No primitive-root hypothesis is needed for this argument.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayInertia
open NumberField IsDedekindDomain VariableSplitSymbolSupport
open VariableExclusion (powerClass)
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6300

variable {q : ℕ} {E L : Type*} [Field E] [Field L] [NumberField L] [Algebra E L]
    (Q : HeightOneSpectrum (𝓞 L)) [NeZero q]

theorem fixes_unit {g : Gal(L/E)} (hg : g ∈ Q.asIdeal.inertia Gal(L/E))
    (away : (q:𝓞 L) ∉ Q.asIdeal) {x : L} (u : Q.valuation L x = 1)
    (invariant : g (x^q)=x^q) : g x=x := by
  have nx : x≠0 := (Q.valuation L).ne_zero_iff.mp (u ▸ one_ne_zero)
  have pow : (g x/x)^q=1 := by
    rw [div_pow,←map_pow,invariant,div_self (pow_ne_zero _ nx)]
  by_contra h
  have du := unit_diff Q (NeZero.ne q) away pow (mt (div_eq_one_iff_eq nx).mp h)
  have small := inertia_lt Q hg u
  rw [show x-g x=(1-g x/x)*x by rw [sub_mul,one_mul,div_mul_cancel₀ _ nx],
    map_mul,du,u,one_mul] at small
  exact lt_irrefl _ small

variable [NumberField E]

theorem fixes (v : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver v.asIdeal]
    {g : Gal(L/E)} (hg : g ∈ Q.asIdeal.inertia Gal(L/E))
    (away : (q:𝓞 L) ∉ Q.asIdeal) {w : E} (nw : w≠0)
    (ord : (q:ℤ) ∣ WithZero.log (v.valuation E w))
    {α : L} (root : α^q = algebraMap E L w) : g α=α := by
  obtain ⟨c,nc,u,e⟩ := VariableOrbitRayNormalize.radical v Q nw ord root
  have fixed := fixes_unit Q hg away u (by rw [e,g.commutes])
  rw [map_div₀,g.commutes] at fixed
  exact (div_left_inj₀ ((map_ne_zero (algebraMap E L)).mpr nc)).mp fixed

theorem inertia [hq : Fact q.Prime] [IsGalois E L] (deg : Module.finrank E L=q)
    (v : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver v.asIdeal]
    (away : (q:𝓞 L) ∉ Q.asIdeal) {w : Eˣ} (live : powerClass q w≠1)
    (ord : (q:ℤ) ∣ WithZero.log (v.valuation E (w:E)))
    {α : L} (root : α^q = algebraMap E L (w:E)) :
    Q.asIdeal.inertia Gal(L/E) = ⊥ := by
  let _ : Fact (Nat.card Gal(L/E)).Prime := ⟨by
    rw [IsGalois.card_aut_eq_finrank,deg]
    exact hq.out⟩
  refine (Q.asIdeal.inertia Gal(L/E)).eq_bot_or_eq_top_of_prime_card.resolve_right fun top => ?_
  have all : ∀ g : Gal(L/E), g α=α := fun g =>
    fixes Q v (show g ∈ Q.asIdeal.inertia Gal(L/E) by rw [top]; exact Subgroup.mem_top _)
      away w.ne_zero ord root
  obtain ⟨y,e⟩ := (IsGalois.mem_range_algebraMap_iff_fixed α).mpr all
  refine live ((VariableDetection.trivial_iff q w).mpr ⟨y,?_⟩)
  apply (algebraMap E L).injective
  rw [map_pow,e,root]

#print axioms fixes_unit
#print axioms fixes
#print axioms inertia

end
end Proofs.Beal.VariableOrbitRayInertia
