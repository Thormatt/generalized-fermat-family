module

public import Proofs.Beal.VariableOrbitPairFields
public import Proofs.Beal.VariableOrbitWordObstruction
import Mathlib.Tactic

/-! # Trace-zero detection on the doubling orbit for any distinct odd primes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitWordFields
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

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
open VariableOrbitPairFields VariableOrbitWordTransfer
open VariableOrbitBranchUnit (H)

variable {p q : ℕ} {E L K : Type*} [Field E] [Field L] [Field K]

theorem instanceAt (f : L →+* K) (ρ : L ≃+* L) (j : ℕ)
    {x d : PowerClasses q L} (line : OnLine q (f.comp (ρ^j).toRingHom) x d) :
    OnLine q f ((act q ρ)^[j] x) ((act q ρ)^[j] d) := by
  have eq (v : PowerClasses q L) : (act q ρ)^[j] v=act q (ρ^j) v := by
    clear line
    induction j with
    | zero =>
      obtain ⟨u,rfl⟩ := onto v
      rw [pow_zero]
      rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih,pow_succ']
      obtain ⟨u,rfl⟩ := onto v
      rfl
  rw [eq,eq]
  exact second line

variable [NumberField L]
variable [Fact p.Prime] [Fact q.Prime] [CharZero E] {z : E}
    (ho : Odd p) (hz : IsPrimitiveRoot z p) (hq : Odd q) (ne : p ≠ q)
    (i : E →+* L) (br : Branch)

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
    {N : ℕ} (pos : 0 < N) (nonres : Nat.Coprime (2^N-1) q)
    (orbit : 2^N ≡ 1 [MOD p] ∨ 2^N+1 ≡ 0 [MOD p])
    (u : List (ℕ × ℤ)) (sum : (q:ℤ) ∣ (u.map Prod.snd).sum)
    (det : Detects (F:=PowerClasses q K) (act q τ) (act q J) (act q S) resF (· ∈ supported p q L) b
      (word (act q ρ) (cl q i (H hz)) u))
    {x : PowerClasses q L} (hx : Good q (i (beta p q z br)) J.toRingHom d x)
    {n : ℤ} (hn : ¬(q:ℤ) ∣ n) (eq : act q τ x / x=d^n)
    (lines : ∀ j<N, OnLine q (f.comp (ρ^j).toRingHom) x d) : False := by
  have base := fixed (q:=q) ho hz i br sz
  have j : Function.Commute (act q J) (act q ρ) := VariableOrbitInflation.commute (q:=q) J ρ jr
  have s : Function.Commute (act q S) (act q ρ) := VariableOrbitInflation.commute (q:=q) S ρ sr
  have h : Function.Commute (act q J) (act q S) := VariableOrbitInflation.commute (q:=q) J S js
  have brn : VariableOrbitPairTransfer.Branch (G:=PowerClasses q L) (act q ρ) (cl q i (H hz)) d :=
    VariableOrbitBranchAction.branch ho hz hq ne i ρ rot br
  refine VariableOrbitWordObstruction.obstruction (G:=PowerClasses q L) (F:=PowerClasses q K) (act q ρ) (supported p q L) (act q J) (act q S)
    (act q τ) resF (preserve ρ) j s (relative tr) cop hq.coprime_two_left (fun _ => VariableKernel.classes_exponent _)
    pos nonres brn (VariableOrbitBranchAction.period hz hq ne i ρ rot N orbit) (fixed ho hz i br tz)
    u sum det w (period ord) (preserve S) h (relative ts) localStable (member ho hz i br hx) ?sign base hn eq ?lines
  case lines => exact fun j hj => instanceAt f ρ j (lines j hj)
  case sign =>
    obtain ⟨t,sign⟩ := hx.2
    change x * act q J x = d ^ t at sign
    rw [sign,map_zpow,base]


#print axioms instanceAt
#print axioms excluded

end
end Proofs.Beal.VariableOrbitWordFields
