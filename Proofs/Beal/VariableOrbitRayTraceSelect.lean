module

public import Proofs.Beal.VariableOrbitRayTraceLine
import Mathlib.Tactic

/-! # The signed weight-one obligation for the general last-step criterion -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayTraceSelect
open NumberField VariableCover VariableLocalization VariableCusp VariableWitt VariableAmbient
open VariableExclusion (powerClass)
open VariableOrbitRayObstruction (Relations)
open VariableOrbitLastPreimage (active offset)
open VariableOrbitLastDescent (Needed)
open VariableOrbitLastBlock (Blocked)
open VariableOrbitRayTraceModel (Weighted)
open VariableOrbitRayKernel (Line)
open VariableSplitTameCriterion (Admissible)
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

variable {k : Type*} [Field k] [Algebra k E] {β ζ : E} {g : ℕ}

omit [NumberField E] in
/-- The image of the squared reciprocal is fixed by any tame action
fixing the local ordinate. -/
theorem invariant (f : E →+* KM) (v : Eˣ) (hv : (v:E)=((2*β)⁻¹)^2)
    {b : KM} (pos : f β=b) (U : KM →+* KM) (ub : U b=b) :
    powerMap q U (powerMap q f (powerClass q v))=powerMap q f (powerClass q v) := by
  apply congrArg (powerClass q)
  apply Units.ext
  change U (f (v:E))=f (v:E)
  rw [hv,map_pow,map_inv₀,map_mul,map_ofNat,pos,map_pow,map_inv₀,map_mul,map_ofNat,ub]

set_option maxHeartbeats 2200000 in
/-- Supply the weight-one argument of the last criterion. For depth one
only the final phase is needed. -/
theorem one (odd : Odd q) (A : P → Q) (fail : ¬Relations A)
    (f : I → E →+* KM) (pair : ∀ d y, f d y=inc (small d y))
    (j : E →+* E) (v : Eˣ) (hz : IsPrimitiveRoot ζ q)
    (fix : j.comp (algebraMap k E)=algebraMap k E) (neg : j β= -β)
    (hv : (v:E)=((2*β)⁻¹)^2)
    {places : (ZMod p)ˣ → (k →+* T q M)}
    (base : ∀ d, (f d).comp (algebraMap k E)=places d)
    (b : I → KM) (nb : ∀ d, b d≠0) (pos : ∀ d, f d β=b d)
    (t a : I → PowerClasses q KM) (m : ℕ)
    (tv : ∀ d, t d=powerMap q (f d) (powerClass q v))
    (u : Q) (hu : u≠0)
    (read : ∀ d : I, ∃ s x : M, Dg (t d) s ∧ Dg (a d) x ∧
      s≠0 ∧ x^(Nat.card K)-x= -s*i (algebraMap Q K (u*A (d:P))))
    (σ : E →+* E) (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    (U : I → KM →+* KM) (ub : ∀ d, U d (b d)=b d) (uf : ∀ d x, f d (σ x)=U d (f d x))
    (weight : ∀ c, c≠1 → Admissible q β j c → Weighted i small c)
    (early : 1<m → ∀ c, Line (H:=fun _ : I => PowerClasses q KM) (powerMap q σ)
      (Admissible q β j) (fun d => powerMap q (f d)) t q g 1 c →
      ∃ d, powerMap q (small d) c≠1)
    (c : PowerClasses q E)
    (hc : Line (H:=fun _ : I => PowerClasses q KM) (powerMap q σ)
      (Admissible q β j) (fun d => powerMap q (f d)) t q g 1 c)
    (last : Bool) (need : Needed m last) :
    Blocked (k:=k) (K:=fun _ : I => KM) q β places b
      (fun d => active q g 0 last (t d)) (fun d => offset m last (a d)) c := by
  have fixed (d : I) : powerMap q (U d) (t d)=t d := by
    rw [tv]
    exact invariant (f d) v hv (pos d) (U d) (ub d)
  have compat (d : I) (x : PowerClasses q E) :
      powerMap q (f d) (powerMap q σ x)=powerMap q (U d) (powerMap q (f d) x) := by
    obtain ⟨z,rfl⟩ := VariableOrbitInflation.onto x
    exact congrArg (powerClass q) (Units.ext (uf d (z:E)))
  have large : 1<q-1 := by
    have h := hq.out.two_le
    obtain ⟨r,e⟩ := odd
    omega
  obtain ⟨adm,live,kill,_⟩ := (VariableOrbitRayTraceLine.literal _ _ _ _ gen
    (fun _ => VariableKernel.classes_exponent) (fun d => powerMap q (U d))
    compat fixed le_rfl large c).mp hc
  exact VariableOrbitRayTracePhases.phases i small odd A fail f j v hz live adm.2 fix neg hv
    base kill pair b nb pos t a m tv u hu read (weight c live adm) (fun hm => early hm c hc)
    g last need

#print axioms invariant
#print axioms one

end
end Proofs.Beal.VariableOrbitRayTraceSelect
