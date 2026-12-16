module

public import Proofs.Beal.VariableOrbitRayBlock
public import Proofs.Beal.VariableOrbitMotionModel
public import Proofs.Beal.VariableOrbitMotionWitt
import Mathlib.Tactic

/-! # A final obstruction with no choice of a Kummer model in the input -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayCriterion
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
    (g : (ZMod p)ˣ → (E →+* T q (ZMod q)))
local notation "inc" => VariableOrbitWittInclude.ext q i

/-- Arithmetic condition on the restrictions of Frobenius above q. -/
def Weighted (c : PowerClasses q E) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [Algebra E L]
    (τ : Gal(L/E)) (F : I → L →+* KM) (h : I → ℕ),
    Module.finrank E L=q → τ≠1 → powerMap q (algebraMap E L) c=1 →
    (∀ d u, F d (algebraMap E L u)=inc (g d u)) →
    (∀ d y, φ (F d y)=F d ((τ^h d) y)) → Relations (extend q h)

theorem last (odd : Odd q) (hw : IsPrimitiveRoot w p) (large : 2<p) (lt : p<q)
    (f : I → E →+* KM) (j : E →+* E) (v : Eˣ)
    (hz : IsPrimitiveRoot ζ q) (live : c≠1) (sign : powerMap q j c=c⁻¹)
    (fix : j.comp (algebraMap k E)=algebraMap k E) (neg : j β= -β)
    (hv : (v:E)=((2*β)⁻¹)^2)
    {places : (ZMod p)ˣ → (k →+* T q M)}
    (base : ∀ d, (f d).comp (algebraMap k E)=places d) (kill : ∀ d, powerMap q (f d) c=1)
    (sq : ∀ d y, f d y=inc (g d y))
    (b : I → KM) (nb : ∀ d, b d≠0) (pos : ∀ d, f d β=b d)
    (t a : I → PowerClasses q KM) (n : ℕ)
    (fixed : ∀ d, powerMap q φ (t d)=t d) (u : Q) (hu : u≠0)
    (read : ∀ d, ∃ s x : M, Dg (powerMap q (f d) (powerClass q v)) s ∧ Dg (a d) x ∧
      s≠0 ∧ x^q-x= -s*i (u*ray (phase w (d:P))))
    (weight : Weighted (p:=p) i g c) :
    Blocked (k:=k) (K:=fun _ : I => KM) q β places b t (fun d => offset n true (a d)) c := by
  obtain ⟨L,_,_,_,_,_,D,act,val⟩ :=
    VariableOrbitMotionModel.model j v f hz live sign fix neg hv base kill
  have comp (d) (y : E) : D.f d (algebraMap E L y)=inc (g d y) :=
    (act d y).trans (sq d y)
  choose h _ move _ using fun d => VariableOrbitMotionWitt.motion D.τ i (D.f d) (g d)
    (comp d) D.degree D.nt hz D.killed live
  refine VariableOrbitRayBlock.rule_out i odd hw large lt D h move b nb
    (fun d => (act d β).trans (pos d)) t a n fixed u hu ?_
    (weight L D.τ D.f h D.degree D.nt D.killed comp move)
  intro d
  rw [val]
  exact read d

#print axioms last

end
end Proofs.Beal.VariableOrbitRayCriterion
