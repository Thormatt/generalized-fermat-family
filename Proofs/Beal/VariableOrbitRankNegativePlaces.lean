module

public import Proofs.Beal.VariableOrbitRankNegativeDivision
public import Proofs.Beal.VariableOrbitRankProjection
public import Proofs.Beal.VariableOrbitRankRadical
import Mathlib.Tactic

/-! # Local negative-twist charts modulo the branch class -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankNegativePlaces
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open NumberField VariableCover VariableLocalization
open VariableAwayFields (xi xi_primitive)
open VariableOrbitRayTame (gal)
open VariableSplitThirdChain (D)
open VariableSplitSigned (signedCharacter)
open VariableAmbient VariableWitt
open VariableOrbitRayTraceBranch (small)
open VariableOrbitWittInclude (ext)
open VariableOrbitRankQuotient (ModOut proj)

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [ho : Fact (Odd q)]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {K M : Type} [Field K] [Finite K] [CharP K q] {w : K}
    [Field M] [Finite M] [CharP M q]
    (h : VariableAwayFields.Range p q) (hw : IsPrimitiveRoot w p)
    (i : K →+* M)
local notation "U" => (ZMod p)ˣ

def f (t : U) : E →+* T q M := (ext q i).comp (small E h hw t)

omit ho in
theorem primitive (t : U) : IsPrimitiveRoot (f E h hw i t (xi E h)) q :=
  (xi_primitive E h).map_of_injective (f E h hw i t).injective

variable {β : E} (ne : β ≠ 0)
    [∀ t : (ZMod p)ˣ, IsDedekindDomain (Cover q ((f E h hw i t β)^2))]
local notation "f₀" => f E h hw i

abbrev Fiber (t : U) := ClassGroup (Cover q ((f₀ t β)^2))

def branch (t : U) : Fiber E h hw i (β:=β) t :=
  VariableSplitStable.generator q (f₀ t β) rfl

def char (t : U) : Fiber E h hw i (β:=β) t →* PowerClasses q (T q M) :=
  signedCharacter q (β:=f₀ t β) rfl ((map_ne_zero (f₀ t)).mpr ne)

local notation "br" => branch E h hw i (β:=β)
local notation "χ₁" => char E h hw i ne

def Visible : Prop := ∀ t : U, χ₁ t (br t) ≠ 1

def turn (t : U) : Fiber E h hw i (β:=β) t →* Fiber E h hw i (β:=β) t :=
  rotateClass (f₀ t (xi E h)) (primitive E h hw i t).pow_eq_one

omit ho in
theorem fixed (t : U) : turn E h hw i t (br t) = br t :=
  VariableSplitStable.rotate_generator _ _ (primitive E h hw i t) _ rfl

theorem invariant (t : U) (x : Fiber E h hw i (β:=β) t) :
    χ₁ t (turn E h hw i t x) = χ₁ t x :=
  VariableSplitTorsion.invariant _ (primitive E h hw i t) rfl ((map_ne_zero (f₀ t)).mpr ne) x

abbrev L := ∀ t : U, ModOut (br t)

def step (t : U) : ModOut (br t) →* ModOut (br t) :=
  D (VariableOrbitRankQuotient.rotate _ (fixed E h hw i t))

def delta : L E h hw i (β:=β) →* L E h hw i (β:=β) :=
  MonoidHom.pi fun t => (step E h hw i t).comp (Pi.evalMonoidHom _ t)

theorem injective (visible : Visible E h hw i ne) :
    Function.Injective (delta E h hw i (β:=β)) := by
  intro x y eq
  funext t
  exact VariableOrbitRankQuotient.injective (H:=PowerClasses q (T q M)) _ (fixed E h hw i t)
    (χ₁ t) (invariant E h hw i ne t)
    (VariableSplitTorsion.fixed_power _ (primitive E h hw i t) rfl ((map_ne_zero (f₀ t)).mpr ne))
    (VariableSplitTorsion.killed _ (primitive E h hw i t) rfl)
    (visible t) (congrFun eq t)

theorem power (visible : Visible E h hw i ne) :
    Function.Injective (fun y : L E h hw i (β:=β) => y^q) :=
  VariableOrbitRankProjection.power (br) fun t =>
    VariableOrbitRankLocal.quotient (H:=PowerClasses q (T q M)) q _ (VariableSplitLambdaCover.class_norm _ _
      (primitive E h hw i t)) (fixed E h hw i t) (χ₁ t) (invariant E h hw i ne t)
      (VariableSplitTorsion.fixed_power _ (primitive E h hw i t) rfl ((map_ne_zero (f₀ t)).mpr ne))
      (VariableSplitTorsion.killed _ (primitive E h hw i t) rfl) (visible t)

omit ho in
theorem iterate (n : ℕ) (x : L E h hw i (β:=β)) (t : U) :
    (delta E h hw i)^[n] x t = (step E h hw i t)^[n] (x t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact congrArg (step E h hw i t) ih

omit ho in
theorem image (y : L E h hw i (β:=β)) : ∃ x, (delta E h hw i)^[q-1] x = y^q := by
  have each (t : U) : ∃ z, (step E h hw i t)^[q-1] z = (y t)^q :=
    (VariableOrbitRankLocal.quotient_image q _
      (VariableSplitLambdaCover.class_norm _ _ (primitive E h hw i t))
      (fixed E h hw i t) _).mp ⟨y t,rfl⟩
  choose x hx using each
  refine ⟨x,funext fun t => ?_⟩
  rw [iterate]
  exact hx t

#print axioms primitive
#print axioms fixed
#print axioms invariant
#print axioms injective
#print axioms power
#print axioms iterate
#print axioms image

end
end Proofs.Beal.VariableOrbitRankNegativePlaces
