module

public import Proofs.Beal.VariableOrbitRayFamily
import Mathlib.Tactic

/-! # Reduce both phases at weight one to an earlier nonsplitting condition -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayPhases
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableCover VariableLocalization VariableCusp VariableWitt VariableAmbient
open VariableOrbitLastPreimage (offset)
open VariableOrbitSumFrobenius (increment)
variable {q : ℕ} [Fact q.Prime]
    {M : Type*} [Field M] [Finite M] [CharP M q] (i : ZMod q →+* M)
local notation "φ" => VariableOrbitWittInclude.ext q (frobenius M q)
local notation "Dg" => Reads q (ρ q M) (incl q M)
local notation "Q" => ZMod q
open NumberField VariableOrbitSumMotion
open VariableOrbitRayObstruction (Relations excludes)
open VariableOrbitRayFourier (phase)
open VariableOrbitRayAxis (ray)
open VariableOrbitLastBlock (Blocked)
variable {p : ℕ} [Fact p.Prime] {w : ZMod q}
local notation "P" => ZMod p
local notation "I" => (ZMod p)ˣ
local notation "KM" => T q M

open VariableExclusion (powerClass)
open VariableOrbitRayBlock (extend)
variable {k : Type*} {E : Type} [Field k] [Field E] [NumberField E] [Algebra k E]
    {β ζ : E} {c : PowerClasses q E}
    (g : (ZMod p)ˣ → E →+* T q (ZMod q))
local notation "inc" => VariableOrbitWittInclude.ext q i

open VariableOrbitLastPreimage (active)
open VariableOrbitLastDescent (Needed)
open VariableOrbitRayCriterion (Weighted)
theorem phases (odd : Odd q) (hw : IsPrimitiveRoot w p) (large : 2<p) (lt : p<q)
    (f : I → E →+* KM) (j : E →+* E) (v : Eˣ)
    (hz : IsPrimitiveRoot ζ q) (live : c≠1) (sign : powerMap q j c=c⁻¹)
    (fix : j.comp (algebraMap k E)=algebraMap k E) (neg : j β= -β)
    (hv : (v:E)=((2*β)⁻¹)^2)
    {places : (ZMod p)ˣ → (k →+* T q M)}
    (base : ∀ d, (f d).comp (algebraMap k E)=places d) (kill : ∀ d, powerMap q (f d) c=1)
    (sq : ∀ d y, f d y=inc (g d y))
    (b : I → KM) (nb : ∀ d, b d≠0) (pos : ∀ d, f d β=b d)
    (t a : I → PowerClasses q KM) (n : ℕ)
    (tv : ∀ d, t d=powerMap q (f d) (powerClass q v))
    (visible : ∀ d, t d≠1) (u : Q) (hu : u≠0)
    (read : ∀ d, ∃ s x : M, Dg (t d) s ∧ Dg (a d) x ∧
      s≠0 ∧ x^q-x= -s*i (u*ray (phase w (d:P))))
    (weight : Weighted i g c)
    (early : 1<n → ∃ d, powerMap q (g d) c≠1)
    (gen : ℕ) (last : Bool) (need : Needed n last) :
    Blocked (k:=k) (K:=fun _ : I => KM) q β places b
      (fun d => active q gen 0 last (t d)) (fun d => offset n last (a d)) c := by
  have fixed (d : I) : powerMap q φ (t d)=t d := by
    rw [tv]
    exact VariableOrbitMotionDisk.fixed i v (f d) (g d) (sq d)
  have act (d : I) : active q gen 0 last (t d)=t d := by simp [active]
  simp_rw [act]
  cases last
  · obtain ⟨d,moves⟩ := early need
    have vis := visible d
    rw [tv] at vis
    exact VariableOrbitMotionCriterion.blocked φ inc g j v f b t (fun d => offset n false (a d))
      hz live sign fix neg hv base kill (VariableOrbitWittGal.fixed q i)
      (VariableOrbitWittGal.descend q i) sq nb d (fixed d) (Or.inl ⟨moves,vis,by simp [offset]⟩)
  · refine VariableOrbitRayCriterion.last i g odd hw large lt f j v hz live sign fix neg hv
      base kill sq b nb pos t a n fixed u hu ?_ weight
    intro d
    rw [←tv]
    exact read d

#print axioms phases

end
end Proofs.Beal.VariableOrbitRayPhases
