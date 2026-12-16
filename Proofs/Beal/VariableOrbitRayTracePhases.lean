module

public import Proofs.Beal.VariableOrbitRayTraceCommon
public import Proofs.Beal.VariableOrbitMotionCriterion
public import Proofs.Beal.VariableOrbitLastCriterion
import Mathlib.Tactic

/-! # The two weight-one divisions over arbitrary finite residue fields -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayTracePhases
open NumberField VariableCover VariableLocalization VariableCusp VariableWitt VariableAmbient
open VariableExclusion (powerClass)
open VariableOrbitRayObstruction (Relations)
open VariableOrbitLastPreimage (active offset)
open VariableOrbitLastDescent (Needed)
open VariableOrbitLastBlock (Blocked)
open VariableOrbitRayTraceModel (Weighted)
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

omit [NumberField E] in
/-- Every enlarged image of a global class is fixed by the full traversal. -/
theorem fixed (f : I → E →+* KM) (pair : ∀ d y, f d y=inc (small d y))
    (d : I) (x : PowerClasses q E) :
    powerMap q φ (powerMap q (f d) x) = powerMap q (f d) x := by
  obtain ⟨v,rfl⟩ := VariableOrbitInflation.onto x
  apply VariableOrbitMotionBranch.fixed
  intro y
  rw [pair,VariableOrbitRayTraceFixed.fixed]

theorem visible (odd : Odd q) {t : PowerClasses q KM} {s : M}
    (ht : Dg t s) (hs : s≠0) : t≠1 := by
  intro e
  rw [e] at ht
  exact hs (VariableSplitWitt.detect odd _ ht)

variable {k : Type*} [Field k] [Algebra k E] {β ζ : E} {c : PowerClasses q E}

set_option maxHeartbeats 2200000 in
/-- The early case uses a nonsplit image in the small field. The last
case is forced by the arithmetic relations and the common digit profile. -/
theorem phases (odd : Odd q) (A : P → Q) (fail : ¬Relations A)
    (f : I → E →+* KM) (j : E →+* E) (v : Eˣ)
    (hz : IsPrimitiveRoot ζ q) (live : c≠1) (sign : powerMap q j c=c⁻¹)
    (fix : j.comp (algebraMap k E)=algebraMap k E) (neg : j β= -β)
    (hv : (v:E)=((2*β)⁻¹)^2)
    {places : (ZMod p)ˣ → (k →+* T q M)}
    (base : ∀ d, (f d).comp (algebraMap k E)=places d) (kill : ∀ d, powerMap q (f d) c=1)
    (pair : ∀ d y, f d y=inc (small d y))
    (b : I → KM) (nb : ∀ d, b d≠0) (pos : ∀ d, f d β=b d)
    (t a : I → PowerClasses q KM) (m : ℕ)
    (tv : ∀ d, t d=powerMap q (f d) (powerClass q v))
    (u : Q) (hu : u≠0)
    (read : ∀ d : I, ∃ s x : M, Dg (t d) s ∧ Dg (a d) x ∧
      s≠0 ∧ x^(Nat.card K)-x= -s*i (algebraMap Q K (u*A (d:P))))
    (weight : Weighted i small c)
    (early : 1<m → ∃ d, powerMap q (small d) c≠1)
    (gen : ℕ) (last : Bool) (need : Needed m last) :
    Blocked (k:=k) (K:=fun _ : I => KM) q β places b
      (fun d => active q gen 0 last (t d)) (fun d => offset m last (a d)) c := by
  have dir (d : I) : powerMap q φ (t d)=t d := by
    rw [tv]
    exact fixed i small f pair d _
  have act (d : I) : active q gen 0 last (t d)=t d := by simp [active]
  simp_rw [act]
  cases last
  · obtain ⟨d,moves⟩ := early need
    obtain ⟨s,x,hs,_,nz,_⟩ := read d
    have vis := visible odd hs nz
    rw [tv] at vis
    exact VariableOrbitMotionCriterion.blocked φ inc small j v f b t (fun d => offset m false (a d))
      hz live sign fix neg hv base kill (VariableOrbitRayTraceFixed.fixed q i)
      (VariableOrbitRayTraceFixed.descend q i) pair nb d (dir d) (Or.inl ⟨moves,vis,by simp [offset]⟩)
  · refine VariableOrbitRayTraceModel.last i small odd A fail f j v hz live sign fix neg hv
      base kill pair b nb pos t a m dir u hu ?_ weight
    intro d
    rw [←tv]
    exact read d

#print axioms fixed
#print axioms visible
#print axioms phases

end
end Proofs.Beal.VariableOrbitRayTracePhases
