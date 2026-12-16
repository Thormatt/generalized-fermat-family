module

public import Proofs.Beal.VariableOrbitUnitCriterion
import Mathlib.Tactic

/-! # Detection modulo a subgroup of local power classes

If every element of the subgroup becomes trivial in a larger field,
detection in that larger field implies detection in the quotient.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitUnitQuotient
open VariableCover VariableLocalization VariableOrbitCubicTransfer
open VariableExclusion (powerClass)
open VariableOrbitInflation (onto)
noncomputable section

variable {G F H : Type*} [CommGroup G] [CommGroup F] [CommGroup H]
    {τ J S : G →* G} {f : G →* F} {P : G → Prop} {b : ℕ} {d : G}

theorem quotient {B : Subgroup F} {h : F →* H} (kill : B ≤ h.ker)
    (det : Detects τ J S (h.comp f) P b d) :
    Detects τ J S ((QuotientGroup.mk' B).comp f) P b d := by
  intro w hw j s e eq
  exact det w hw j s e (kill ((QuotientGroup.eq_one_iff (f w)).mp eq))

variable {q : ℕ} {L K T : Type*} [Field L] [Field K] [Field T]

theorem compose (u : K →+* T) (v : L →+* K) :
    powerMap q (u.comp v) = (powerMap q u).comp (powerMap q v) := by
  ext c
  rfl

abbrev Modulo (t j s : G →* G) (v : G →* F) (B : Subgroup F)
    (A : G → Prop) (e : ℕ) (y : G) :=
  Detects t j s ((QuotientGroup.mk' B).comp v) A e y

theorem through {B : Subgroup (PowerClasses q K)} {u : K →+* T} {v : L →+* K}
    {t j s : PowerClasses q L →* PowerClasses q L} {A : PowerClasses q L → Prop}
    {y : PowerClasses q L} (kill : B ≤ (powerMap q u).ker)
    (det : Detects (G:=PowerClasses q L) (F:=PowerClasses q T) t j s (powerMap q (u.comp v)) A b y) :
    Modulo (G:=PowerClasses q L) (F:=PowerClasses q K) t j s (powerMap q v) B A b y := by
  rw [compose] at det
  exact quotient (G:=PowerClasses q L) (F:=PowerClasses q K) (H:=PowerClasses q T) kill det

/-- It suffices to check the kernel condition on generators of B. -/
theorem span {B : Subgroup F} {h : F →* H} {I : Type*} (x : I → F)
    (gen : B ≤ Subgroup.closure (Set.range x)) (kill : ∀ i, h (x i) = 1) :
    B ≤ h.ker :=
  gen.trans ((Subgroup.closure_le _).mpr (by
    rintro _ ⟨i,rfl⟩
    exact kill i))

#print axioms quotient
#print axioms compose
#print axioms through
#print axioms span
end
end Proofs.Beal.VariableOrbitUnitQuotient
