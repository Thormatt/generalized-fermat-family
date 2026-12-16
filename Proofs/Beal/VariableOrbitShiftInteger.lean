module

public import Proofs.Beal.VariableOrbitShiftOrdinary
public import Proofs.Beal.VariableOrbitShiftReady
import Mathlib.Tactic

/-! # Signed exclusion from a shifted axis obstruction

After entry the two infinity branches still use their unshifted ray
profiles. Only the ordinary axis passes to the shifted linear powers.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftInteger
open NumberField VariableSubstitution VariableCusp
open VariableOrbitProjectAxisLinear (Data)
open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitRayOrbitSum (primitive)
open VariableOrbitRayTraceInteger (Entry)
open VariableOrbitRayTraceRow (Principal)
open VariableOrbitRayTraceSolves (Inputs)
open VariableSplitWitt (Shift)
open VariableMultiples (Excluded)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 7600

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact (Odd q)]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
    [IsCMField B] {v : B}
    {K : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p)
    (odd : Odd q) (hw : IsPrimitiveRoot w p) {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    {L : ℕ → ℕ}

theorem excluded (weights : Certificate q (-1:(ZMod p)ˣ) L)
    (entry : Entry hv q)
    (ord : orderOf (q:ZMod p)=Module.finrank (ZMod q) K)
    (deg : Odd (Module.finrank (ZMod q) K))
    (recip : Principal p (Module.finrank (ZMod q) K) E)
    (visible : ∀ t (d : (ZMod p)ˣ), Shift h t odd (primitive hw (Units.ne_zero d)))
    (inputs : ∀ t, Inputs E h hv t hw gen)
    (axis : ∀ {a b : ℤ} {k : ℕ}, IsCoprime a b → (q:ℤ)^2 ∣ b →
      Data p q k a b v → False) : Excluded p q := by
  intro a b c nz prim eq
  obtain ⟨hab,hc⟩ := mul_ne_zero_iff.mp nz
  have real := entry prim eq hc
  obtain ⟨t,P,P₀,global⟩ := choose_points hv hab (points hv odd real)
  by_cases e : t = .axis
  · subst t
    cases global with
    | axis u y ε _ ax _ _ =>
      exact VariableOrbitShiftOrdinary.exclude hv h odd weights hab prim eq hc real.1
        ax.2.1 ax.2.2.2.2.1 axis
  exact VariableOrbitRayTraceSolves.contradiction E h hv t odd hw gen global ord recip
    (VariableOrbitShiftReady.nonaxis h hw odd ord deg weights e) (visible t) (inputs t)

#print axioms excluded
end
end Proofs.Beal.VariableOrbitShiftInteger
