module

public import Proofs.Beal.VariableOrbitRayTracePhases
public import Proofs.Beal.VariableOrbitRayTerminal
import Mathlib.Tactic

/-! # A moving trace digit obstructs the terminal affine condition -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayTraceTerminal
open NumberField VariableCover VariableLocalization VariableCusp VariableWitt VariableAmbient
open VariableExclusion (powerClass)
open VariableOrbitRayObstruction (Relations)
open VariableOrbitLastPreimage (active offset)
open VariableOrbitLastDescent (Needed)
open VariableOrbitLastBlock (Blocked)
open VariableOrbitRayTraceModel (Weighted)
open VariableOrbitLineDescent (Terminal)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {p q : ℕ} [Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K]
    {M : Type*} [Field M] [Finite M] [CharP M q] (i : K →+* M)
local notation "φ" => VariableOrbitWittInclude.ext q
  (iterateFrobenius M q (Module.finrank (ZMod q) K))
local notation "Dg" => Reads q (ρ q M) (incl q M)
local notation "Q" => ZMod q
local notation "P" => ZMod p
local notation "I" => (ZMod p)ˣ
local notation "KM" => T q M
local notation "inc" => VariableOrbitWittInclude.ext q i
variable {E : Type} [Field E] [NumberField E] (small : (ZMod p)ˣ → E →+* T q K)

/-- A failed weighted relation sees a nonzero entry at a unit index. -/
theorem nonzero {A : P → Q} (fail : ¬Relations A) : ∃ d : I, A (d:P) ≠ 0 := by
  by_contra! zero
  apply fail
  intro b nb
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases nz : z=0
  · simp [nz,VariableOrbitRayFourier.residue]
  have h : A (b*z)=0 := zero (Units.mk0 (b*z) (mul_ne_zero nb nz))
  rw [h,mul_zero]

omit [CharP K q] in
theorem moves (odd : Odd q) {s x : M} {u R : Q} {a : PowerClasses q KM}
    (ha : Dg a x) (hs : s≠0) (hu : u≠0) (hr : R≠0)
    (dx : x^(Nat.card K)-x= -s*i (algebraMap Q K (u*R))) : powerMap q φ a≠a := by
  intro fix
  have read := VariableOrbitRayTraceMotion.change_digit (K:=K) ha
  rw [fix,div_self',dx] at read
  exact mul_ne_zero (neg_ne_zero.mpr hs)
    ((map_ne_zero i).mpr ((map_ne_zero (algebraMap Q K)).mpr (mul_ne_zero hu hr)))
    (VariableSplitWitt.detect odd _ read)

omit [NumberField E] in
/-- A single nonzero profile entry is enough here. The image of every
global class, including the generator class, is fixed under traversal. -/
theorem moving (odd : Odd q) (A : P → Q) (some : ∃ d : I, A (d:P) ≠ 0)
    (f : I → E →+* KM) (pair : ∀ d y, f d y=inc (small d y))
    (t a : I → PowerClasses q KM) {v : Eˣ}
    (tv : ∀ d, t d=powerMap q (f d) (powerClass q v))
    (u : Q) (hu : u≠0)
    (read : ∀ d : I, ∃ s x : M, Dg (t d) s ∧ Dg (a d) x ∧
      s≠0 ∧ x^(Nat.card K)-x= -s*i (algebraMap Q K (u*A (d:P))))
    (σ : PowerClasses q E →* PowerClasses q E) (adm : PowerClasses q E → Prop) (m : ℕ) :
    Terminal (H:=fun _ : I => PowerClasses q KM) m σ adm (fun d => powerMap q (f d)) t a := by
  obtain ⟨d,nd⟩ := some
  obtain ⟨s,x,_,ax,ns,diff⟩ := read d
  refine VariableOrbitRayTerminal.terminal _ _ _ _ _ m d (powerMap q φ)
    (VariableOrbitRayTracePhases.fixed i small f pair d) ?_ (moves i odd ax ns hu nd diff)
  change powerMap q φ (t d)=t d
  rw [tv]
  exact VariableOrbitRayTracePhases.fixed i small f pair d _

omit [NumberField E] in
theorem terminal (odd : Odd q) (A : P → Q) (fail : ¬Relations A)
    (f : I → E →+* KM) (pair : ∀ d y, f d y=inc (small d y))
    (t a : I → PowerClasses q KM) {v : Eˣ}
    (tv : ∀ d, t d=powerMap q (f d) (powerClass q v))
    (u : Q) (hu : u≠0)
    (read : ∀ d : I, ∃ s x : M, Dg (t d) s ∧ Dg (a d) x ∧
      s≠0 ∧ x^(Nat.card K)-x= -s*i (algebraMap Q K (u*A (d:P))))
    (σ : PowerClasses q E →* PowerClasses q E) (adm : PowerClasses q E → Prop) (m : ℕ) :
    Terminal (H:=fun _ : I => PowerClasses q KM) m σ adm (fun d => powerMap q (f d)) t a :=
  moving i small odd A (nonzero fail) f pair t a tv u hu read σ adm m

#print axioms nonzero
#print axioms moves
#print axioms moving
#print axioms terminal

end
end Proofs.Beal.VariableOrbitRayTraceTerminal
