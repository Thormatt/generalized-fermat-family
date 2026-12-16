module

public import Proofs.Beal.VariableOrbitRankRatio
import Mathlib.Tactic

/-! # Detection of a quotient by simultaneous prime multipliers

The radical representatives need only be closed under quotients as
regards the unramifiedness input. The selected set of power classes can
be arbitrary. A character property may be carried along the injection.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankDetect
noncomputable section
open NumberField IsDedekindDomain Polynomial VariableCover
open VariableOrbitMotionSign (rad)
open VariableExclusion (powerClass)
open VariableOrbitRankMultiplier (Pairs)
open VariableOrbitArtinDetect (Detect)
open scoped IsMulCommutative
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

variable {q : ℕ} [Fact q.Prime] {E : Type} [Field E] [NumberField E]

/-- Data from an everywhere unramified prime radical. -/
def Line (q : ℕ) (x : Eˣ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra E L)
    (_ : FiniteDimensional E L) (_ : IsAbelianGalois E L) (_ : IsSplittingField E L (rad q x))
    (τ : Gal(L/E)), Module.finrank E L=q ∧ τ≠1 ∧
    ∀ P : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 E) P.asIdeal

variable [IsTotallyComplex E] (detect : Detect) {ξ : E} (hz : IsPrimitiveRoot ξ q)
    {x y : Eˣ} {χ : ClassGroup (𝓞 E) →* rootsOfUnity q E}

include detect hz

theorem equal (hx : Pairs q x χ) (hy : Pairs q y χ)
    (line : powerClass q (x/y) ≠ 1 → Line q (x/y)) :
    powerClass q x = powerClass q y := by
  by_contra bad
  have live : powerClass q (x/y) ≠ 1 := by rwa [_root_.map_div,Ne,div_eq_one]
  obtain ⟨L,fl,nl,al,fd,ab,split,τ,_,nt,ur⟩ := line live
  have lift (P : HeightOneSpectrum (𝓞 E)) :
      ∃ W : HeightOneSpectrum (𝓞 L), W.asIdeal.LiesOver P.asIdeal := by
    obtain ⟨⟨Q,hQ,h⟩⟩ := P.asIdeal.nonempty_primesOver (S:=𝓞 L)
    exact ⟨⟨Q,hQ,Ideal.ne_bot_of_liesOver_of_ne_bot P.ne_bot Q⟩,h⟩
  choose w hw using lift
  exact nt (detect w ur hw (fun P => VariableOrbitRankRatio.frobenius hx hy hz live ur (hw P)) τ)

theorem selection (S : Set (PowerClasses q E)) (R : Eˣ → Prop)
    (G : PowerClasses q E → (ClassGroup (𝓞 E) →* rootsOfUnity q E) → Prop)
    (rep : ∀ c ∈ S, ∃ x, powerClass q x = c ∧ R x)
    (line : ∀ x y, R x → R y → powerClass q (x/y) ≠ 1 → Line q (x/y))
    (chooseχ : ∀ x, R x → ∃ f, Pairs q x f ∧ G (powerClass q x) f) :
    ∃ f : S ↪ (ClassGroup (𝓞 E) →* rootsOfUnity q E), ∀ c : S, G c.val (f c) := by
  choose x hx rx using fun c : S => rep c.val c.property
  choose f hf gf using fun c : S => chooseχ (x c) (rx c)
  have inj : Function.Injective f := by
    intro c d e
    have h : Pairs q (x c) (f c) := hf c
    rw [e] at h
    apply Subtype.ext
    exact (hx c).symm.trans ((equal detect hz h (hf d) (line _ _ (rx c) (rx d))).trans (hx d))
  exact ⟨⟨f,inj⟩,fun c => (hx c) ▸ gf c⟩

#print axioms equal
#print axioms selection
end
end Proofs.Beal.VariableOrbitRankDetect
