module

public import Proofs.Beal.VariableOrbitBranchAway
public import Proofs.Beal.VariableOrbitPairTransfer
public import Proofs.Beal.VariableOrbitInflation
public import Proofs.Beal.VariableSplitInertiaSeven
public import Proofs.Beal.VariableSplitTameLine
import Mathlib.Tactic

/-! # Two local branch lines suffice for a common target test

The only order condition on the rotation multiplier is coprimality
with q. The place map can have a nontrivial kernel on power classes,
provided that kernel is stable under the tame lift.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairFields
open NumberField IsDedekindDomain VariableCover VariableLocalization
open VariableCusp VariableOrbitBranchUnit VariableOrbitSevenVirtual
open VariableExclusion (powerClass)
open VariableOrbitSymbolAction (act component)
open VariableOrbitInflation (onto commute)
open VariableOrbitCubicTransfer (Detects)
open VariableOrbitDefectAverage (Weights)
open VariableSplitTameLine (OnLine)
open VariableSplitTameSign (Good)
open VariableOrbitBranchAction (cl)
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

variable {p q : ℕ} {E L K : Type*} [Field E] [Field L] [Field K]

theorem iterate (A : L ≃+* L) (n : ℕ) (u : Lˣ) :
    (act q A)^[n] (powerClass q u) =
      powerClass q ((Units.map A.toMonoidHom)^[n] u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    rfl

theorem val_iterate (A : L ≃+* L) (n : ℕ) (u : Lˣ) :
    (((Units.map A.toMonoidHom)^[n] u : Lˣ):L) = A^[n] (u:L) :=
  Function.Semiconj.iterate_right
    (show Function.Semiconj (fun z : Lˣ => (z:L)) (Units.map A.toMonoidHom) A
      from fun _ => rfl) n u

theorem period {S : L ≃+* L} {l : ℕ} (h : ∀ x, S^[l] x=x)
    (x : PowerClasses q L) : (act q S)^[l] x=x := by
  obtain ⟨v,rfl⟩ := onto x
  rw [iterate]
  exact congrArg _ (Units.ext ((val_iterate S l v).trans (h _)))

theorem relative {τ A : L ≃+* L} {n : ℕ}
    (h : ∀ x, τ (A x)=A (τ^[n] x)) (x : PowerClasses q L) :
    act q τ (act q A x) = act q A ((act q τ)^[n] x) := by
  obtain ⟨v,rfl⟩ := onto x
  rw [iterate]
  apply congrArg (powerClass q)
  apply Units.ext
  change τ (A (v:L)) = A _
  rw [h,val_iterate]

theorem stable {S : L ≃+* L} {f : L →+* K} {σ : K →+* K}
    (h : ∀ x, f (S x)=σ (f x)) (x : PowerClasses q L)
    (k : powerMap q f x=1) : powerMap q f (act q S x)=1 := by
  obtain ⟨v,rfl⟩ := onto x
  have e : powerMap q f (act q S (powerClass q v)) =
      powerMap q σ (powerMap q f (powerClass q v)) :=
    congrArg (powerClass q) (Units.ext (h (v:L)))
  rw [e,k,map_one]

variable [NumberField L]

def supported (p q : ℕ) (L : Type*) [Field L] [NumberField L] :
    Subgroup (PowerClasses q L) where
  carrier := {x | ∃ w : Lˣ, powerClass q w=x ∧ Away p q w}
  one_mem' := by
    refine ⟨1,map_one _,fun v _ => ?_⟩
    simp
  mul_mem' := by
    rintro x y ⟨w,rfl,hw⟩ ⟨u,rfl,hu⟩
    refine ⟨w*u,map_mul _ _ _,fun v hv => ?_⟩
    rw [Units.val_mul,map_mul,WithZero.log_mul
      ((v.valuation L).ne_zero_iff.mpr w.ne_zero) ((v.valuation L).ne_zero_iff.mpr u.ne_zero)]
    exact dvd_add (hw v hv) (hu v hv)
  inv_mem' := by
    rintro x ⟨w,rfl,hw⟩
    refine ⟨w⁻¹,map_inv _ _,fun v hv => ?_⟩
    rw [Units.val_inv_eq_inv_val,map_inv₀,WithZero.log_inv]
    exact dvd_neg.mpr (hw v hv)

theorem preserve (A : L ≃+* L) (x : PowerClasses q L)
    (h : x ∈ supported p q L) : act q A x ∈ supported p q L := by
  obtain ⟨v,rfl,hv⟩ := h
  refine ⟨Units.map A.toMonoidHom v,rfl,fun P hP => ?_⟩
  obtain ⟨Q,_,eq⟩ := VariableSplitInertiaSeven.transport A P
  have hQ : (p:𝓞 L) ∉ Q.asIdeal := by
    rw [←Q.valuation_eq_one_iff_notMem (K:=L),←eq,map_natCast,map_natCast]
    simpa only [map_natCast] using (P.valuation_eq_one_iff_notMem (K:=L)).mpr hP
  change (q:ℤ) ∣ WithZero.log (P.valuation L (A (v:L)))
  rw [eq]
  exact hv Q hQ

omit [NumberField L] in
theorem second {R : L ≃+* L} {f : L →+* K} {x d : PowerClasses q L}
    (line : OnLine q (f.comp R.toRingHom) x d) :
    OnLine q f (act q R x) (act q R d) := by
  have e (y : PowerClasses q L) :
      powerMap q f (act q R y) = powerMap q (f.comp R.toRingHom) y := by
    obtain ⟨v,rfl⟩ := onto y
    rfl
  simpa only [OnLine,e] using line

variable [Fact p.Prime] [Fact q.Prime] [CharZero E] {z : E}
    (ho : Odd p) (hz : IsPrimitiveRoot z p) (hq : Odd q) (ne : p ≠ q)
    (i : E →+* L) (br : Branch)

omit [NumberField L] [Fact q.Prime] in
theorem fixed {A : L ≃+* L} (h : A (i z)=i z) :
    act q A (cl q i (η q ho hz br)) = cl q i (η q ho hz br) := by
  apply VariableOrbitBranchAction.rotate
  change A (i (((2*beta p q z br)⁻¹)^2)) = i (((2*beta p q z br)⁻¹)^2)
  cases br <;> simp only [beta,Branch.scale,map_pow,map_inv₀,map_mul,map_ofNat,map_div₀,
    map_natCast,map_sub,map_add,map_one,h]

theorem member {J : L ≃+* L} {x : PowerClasses q L}
    (hx : Good q (i (beta p q z br)) J.toRingHom (cl q i (η q ho hz br)) x) :
    x ∈ supported p q L := by
  obtain ⟨v,e,_⟩ := hx.1
  have a := hx.1
  rw [map_beta] at a
  exact ⟨v,e.symm,VariableOrbitSevenVirtual.away ho (hz.map_of_injective i.injective) br a e.symm⟩

variable (f : L →+* K) (ρ J S τ : L ≃+* L)
local notation "d" => cl q i (η q ho hz br)
local notation "resF" => powerMap q f

include hq ne in
theorem excluded {r l a b : ℕ} (w : Weights q l a b)
    (rot : ρ (i z)=(i z)^2) (sz : S (i z)=i z) (tz : τ (i z)=i z)
    (ord : ∀ v, S^[l] v=v)
    (jr : Function.Commute J ρ) (sr : Function.Commute S ρ) (js : Function.Commute J S)
    (tr : ∀ v, τ (ρ v)=ρ (τ^[r] v)) (cop : r.Coprime q)
    (ts : ∀ v, τ (S v)=S (τ^[b] v))
    (localStable : ∀ v, resF v=1 → resF (act q S v)=1)
    (det : Detects (F:=PowerClasses q K) (act q τ) (act q J) (act q S) resF (· ∈ supported p q L) b
      (cl q i (D ho hz)))
    {x : PowerClasses q L} (hx : Good q (i (beta p q z br)) J.toRingHom d x)
    {n : ℤ} (hn : ¬(q:ℤ) ∣ n) (eq : act q τ x / x=d^n)
    (first : OnLine q f x d) (next : OnLine q (f.comp ρ.toRingHom) x d) : False := by
  have base := fixed (q:=q) ho hz i br sz
  have j : Function.Commute (act q J) (act q ρ) := VariableOrbitInflation.commute (q:=q) J ρ jr
  have s : Function.Commute (act q S) (act q ρ) := VariableOrbitInflation.commute (q:=q) S ρ sr
  have h : Function.Commute (act q J) (act q S) := VariableOrbitInflation.commute (q:=q) J S js
  rw [VariableOrbitBranchAction.target ho hz q i ρ rot] at det
  have brn : VariableOrbitPairTransfer.Branch (G:=PowerClasses q L) (act q ρ) (cl q i (H hz)) d :=
    VariableOrbitBranchAction.branch ho hz hq ne i ρ rot br
  have tst : Detects (G:=PowerClasses q L) (F:=PowerClasses q K) (act q τ) (act q J) (act q S)
      resF (· ∈ supported p q L) b (VariableOrbitPairTransfer.target (act q ρ) (cl q i (H hz))) := det
  refine VariableOrbitPairTransfer.two (G:=PowerClasses q L) (F:=PowerClasses q K) (act q ρ) (supported p q L) (act q J) (act q S)
    (act q τ) resF (preserve ρ) j s (relative tr) cop (fun _ => VariableKernel.classes_exponent _)
    brn (fixed ho hz i br tz)
    tst w (period ord) (preserve S) h (relative ts) localStable (member ho hz i br hx) ?sign base hn eq ?first ?second
  case first =>
    refine VariableOrbitTamePlaces.fixed_of_line (G:=PowerClasses q L) (F:=PowerClasses q K)
      (x:=x) (act q S) resF base localStable ?_
    exact first
  case second =>
    have u : act q S (act q ρ d) = act q ρ d := (s _).trans (congrArg (act q ρ) base)
    refine VariableOrbitTamePlaces.fixed_of_line (G:=PowerClasses q L) (F:=PowerClasses q K)
      (x:=act q ρ x) (act q S) resF u localStable ?_
    exact second next
  case sign =>
    obtain ⟨t,sign⟩ := hx.2
    change x * act q J x = d ^ t at sign
    rw [sign,map_zpow,base]

#print axioms preserve
#print axioms stable
#print axioms excluded
end
end Proofs.Beal.VariableOrbitPairFields
