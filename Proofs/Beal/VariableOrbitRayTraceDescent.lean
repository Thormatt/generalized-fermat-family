module

public import Proofs.Beal.VariableOrbitRayTraceSelect
public import Proofs.Beal.VariableOrbitRayDescent
import Mathlib.Tactic

/-! # All tame weights with the entire residue Frobenius orbit -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayTraceDescent
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableCover VariableLocalization VariableCusp VariableWitt VariableAmbient
open VariableOrbitLastPreimage (offset)
open VariableOrbitSumFrobenius (increment)
variable {q : ℕ} [Fact q.Prime]
    {K : Type*} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K]
    {M : Type*} [Field M] [Finite M] [CharP M q] (i : K →+* M)
local notation "φ" => VariableOrbitWittInclude.ext q (frobenius M q)
local notation "Dg" => Reads q (ρ q M) (incl q M)
local notation "Q" => ZMod q
open NumberField VariableOrbitSumMotion
open VariableOrbitRayObstruction (Relations excludes)
open VariableOrbitRayFourier (phase)
open VariableOrbitRayAxis (ray)
open VariableOrbitLastBlock (Blocked)
variable {p : ℕ} [Fact p.Prime]
local notation "P" => ZMod p
local notation "I" => (ZMod p)ˣ
local notation "KM" => T q M

open VariableExclusion (powerClass)
open VariableOrbitRayBlock (extend)
variable {k : Type*} {E : Type} [Field k] [Field E] [NumberField E] [Algebra k E]
    (small : (ZMod p)ˣ → E →+* T q K)
local notation "inc" => VariableOrbitWittInclude.ext q i
open VariableSplitStable VariableSplitTameCriterion
open VariableOrbitRayKernel (Line)
open VariableOrbitRayTraceModel (Weighted)
set_option maxHeartbeats 4500000
set_option maxRecDepth 8500
variable [Fact (Odd q)] [FiniteDimensional k E] {d : k}
  [IsDedekindDomain (Cover q d)] [Fact (Irreducible (branchPoly d))]
  (r : k) (hr : IsPrimitiveRoot r q) (β : E) (hb : β^2=algebraMap k E d)
  (σ : E →+* E) (X : ClassGroup (Cover q d)) (m : ℕ)
  (cop : (Module.finrank k E).Coprime q) (g : ℕ) (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
  (s : k →+* k) (sd : s d=d) (sr : s r=r^g)
  (ex : σ.comp (algebraMap k E)=(algebraMap k E).comp s) (sb : σ β=β)
  (fixed : classMap q s sd X=X)
  (e b : (ZMod p)ˣ → T q M)
  [∀ v : (ZMod p)ˣ, IsDedekindDomain (Cover q (e v))]
  (place : (ZMod p)ˣ → k →+* T q M) (fe : ∀ v, place v d=e v)
  (f : (ZMod p)ˣ → E →+* T q M)
  (sq : ∀ v, (f v).comp (algebraMap k E)=place v)
  (h : ∀ v, b v ^ 2=e v) (ne : ∀ v, b v≠0) (sign : ∀ v, f v β=b v)
  (u : (ZMod p)ˣ → T q M →+* T q M) (ub : ∀ v, u v (b v)=b v) (uf : ∀ v x, f v (σ x)=u v (f v x))
  (A : ∀ v, ClassGroup (Cover q (e v)))
  (root : ∀ v, classMap q (place v) (fe v) X=A v^(q^m:ℕ))
  (nb : β≠0) (j : E →+* E) (ji : j.comp (algebraMap k E)=algebraMap k E)
  (jb : j β= -β)

local notation "t₀" => fun v => VariableSplitSigned.signedCharacter q (h v) (ne v)
  (generator q (b v) (h v))
local notation "a₀" => fun v => VariableSplitSigned.signedCharacter q (h v) (ne v) (A v)
local notation "π" => fun v => powerMap q (f v)
local notation "adm" => Admissible q β j
local notation "lines" => Line (H:=fun _ : I => PowerClasses q KM) (powerMap q σ) adm π t₀ q g

include hr hb nb cop gen sr ex sb fixed sq sign ub uf root ji jb in
theorem excluded (profile : P → Q) (fail : ¬ Relations profile)
    (pair : ∀ v x, f v x=inc (small v x))
    (a : Q) (ha : a≠0)
    (read : ∀ v : I, ∃ y x : M, Dg (t₀ v) y ∧ Dg (a₀ v) x ∧ y≠0 ∧
      x^(Nat.card K)-x= -y*i (algebraMap Q K (a*profile (v:P))))
    (weight : ∀ c, c≠1 → adm c → Weighted i small c)
    (early : 1<m → ∀ c, lines 1 c → ∃ v, powerMap q (small v) c≠1)
    {J : ℕ → PowerClasses q E → Type*} (sel : ∀ w c, J w c → I)
    (rest : ∀ l c, l≠1 → lines l c →
      VariableSplitTameArithmetic.Blocked (k:=k) (K:=fun _ : J l c => KM)
        q β (fun z => place (sel l c z)) c) : False := by
  have odd := (Fact.out : Odd q)
  have vis (v : I) : t₀ v≠1 := by
    intro zero
    obtain ⟨y,x,ty,_,ny,_⟩ := read v
    rw [zero] at ty
    exact ny (VariableSplitWitt.detect odd _ ty)
  let V := Units.mk0 (((2*β)⁻¹)^2) (pow_ne_zero _ (inv_ne_zero (mul_ne_zero two_ne_zero nb)))
  have tv (v : I) : t₀ v=powerMap q (f v) (powerClass q V) :=
    VariableOrbitMotionBranch.character (f v) V (h v) (ne v) rfl (sign v)
  refine VariableOrbitLastCriterion.excluded (K:=fun _ : I => KM) (J:=fun _ _ => I)
    r hr β hb σ X m cop g gen s sd sr ex sb fixed e b place fe f sq h ne sign u ub uf
    A root (fun _ => 0) (fun v => generator q (b v) (h v)) (fun _ => rfl) vis nb j ji jb
    lines sel (VariableOrbitRayKernel.all _ _ _ _ gen VariableKernel.classes_exponent) ?_
    ?_ (fun _ _ v => v) ?_
  · exact VariableOrbitRayTraceTerminal.terminal i small odd profile fail f pair t₀ a₀ tv
      a ha read (powerMap q σ) adm m
  · intro l c nl hc
    exact VariableOrbitLineBlock.ordinary (fun _ n => False.elim (Nat.lt_irrefl 0 n)) (rest l c nl hc)
  · exact VariableOrbitRayTraceSelect.one i small odd profile fail f pair j V
      (hr.map_of_injective (algebraMap k E).injective) ji jb rfl sq b ne sign t₀ a₀ m tv
      a ha read σ gen u ub uf weight early

#print axioms excluded

end
end Proofs.Beal.VariableOrbitRayTraceDescent
