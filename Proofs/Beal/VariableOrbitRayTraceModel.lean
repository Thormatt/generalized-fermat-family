module

public import Proofs.Beal.VariableOrbitRayTraceFixed
public import Proofs.Beal.VariableOrbitRayTraceBlock
public import Proofs.Beal.VariableOrbitMotionModel
public import Proofs.Beal.VariableOrbitMotionDescent
import Mathlib.Tactic

/-! # Extract motion over the residue field and rule out a final offset -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayTraceModel
open NumberField VariableCover VariableLocalization VariableCusp VariableWitt VariableAmbient
open VariableOrbitLastPreimage (offset)
open VariableOrbitLastBlock (Blocked)
open VariableOrbitRayObstruction (Relations)
open VariableOrbitRayBlock (extend)
open VariableExclusion (powerClass)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {q : ℕ} [Fact q.Prime]
    {K : Type*} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K]
    {M : Type*} [Field M] [Finite M] [CharP M q] (i : K →+* M)
local notation "φ" => VariableOrbitWittInclude.ext q
  (iterateFrobenius M q (Module.finrank (ZMod q) K))
local notation "inc" => VariableOrbitWittInclude.ext q i
local notation "KM" => T q M
local notation "Q" => ZMod q

theorem motion {E L : Type*} [Field E] [Field L] [Algebra E L]
    {ζ : E} {c : PowerClasses q E} (τ : Gal(L/E))
    (f : L →+* KM) (g : E →+* T q K) (sq : ∀ u, f (algebraMap E L u)=inc (g u))
    (deg : Module.finrank E L=q) (nt : τ ≠ 1) (hz : IsPrimitiveRoot ζ q)
    (kill : powerMap q (algebraMap E L) c=1) (live : c≠1) :
    ∃ h : ℕ, h<q ∧ (∀ y, φ (f y)=f ((τ^h) y)) ∧ (h=0 ↔ powerMap q g c=1) :=
  VariableOrbitMotionDescent.motion τ f φ inc g
    (VariableOrbitRayTraceFixed.fixed q i) (VariableOrbitRayTraceFixed.descend q i)
    sq deg nt hz kill live

theorem fixed (x : PowerClasses q (T q K)) :
    powerMap q φ (powerMap q inc x) = powerMap q inc x := by
  obtain ⟨v,rfl⟩ := VariableOrbitInflation.onto x
  exact congrArg (powerClass q) (Units.ext (VariableOrbitRayTraceFixed.fixed q i (v:_)))

variable {p : ℕ} [Fact p.Prime] {k : Type*} {E : Type}
    [Field k] [Field E] [NumberField E] [Algebra k E]
    {β ζ : E} {c : PowerClasses q E} (g : (ZMod p)ˣ → E →+* T q K)
local notation "P" => ZMod p
local notation "I" => (ZMod p)ˣ
local notation "Dg" => Reads q (ρ q M) (incl q M)

/-- Arithmetic condition on the full residue traversal of each embedding. -/
def Weighted (c : PowerClasses q E) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [Algebra E L]
    (τ : Gal(L/E)) (F : I → L →+* KM) (h : I → ℕ),
    Module.finrank E L=q → τ≠1 → powerMap q (algebraMap E L) c=1 →
    (∀ d u, F d (algebraMap E L u)=inc (g d u)) →
    (∀ d y, φ (F d y)=F d ((τ^h d) y)) → Relations (extend q h)

set_option maxHeartbeats 2500000 in
/-- Use any digit profile A failing the arithmetic relations. No specific
Kummer model or choice of local motion indices is required in the input. -/
theorem last (odd : Odd q) (A : P → Q) (fail : ¬ Relations A)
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
      s≠0 ∧ x^(Nat.card K)-x= -s*i (algebraMap Q K (u*A (d:P))))
    (weight : Weighted i g c) :
    Blocked (k:=k) (K:=fun _ : I => KM) q β places b t (fun d => offset n true (a d)) c := by
  obtain ⟨L,_,_,_,_,_,D,act,val⟩ :=
    VariableOrbitMotionModel.model j v f hz live sign fix neg hv base kill
  have comp (d) (y : E) : D.f d (algebraMap E L y)=inc (g d y) :=
    (act d y).trans (sq d y)
  choose h _ move _ using fun d => motion i D.τ (D.f d) (g d)
    (comp d) D.degree D.nt hz D.killed live
  refine VariableOrbitRayTraceBlock.against i odd A fail D h move b nb
    (fun d => (act d β).trans (pos d)) t a n fixed u hu ?_
    (weight L D.τ D.f h D.degree D.nt D.killed comp move)
  intro d
  rw [val]
  exact read d

#print axioms motion
#print axioms fixed
#print axioms Weighted
#print axioms last
end
end Proofs.Beal.VariableOrbitRayTraceModel
