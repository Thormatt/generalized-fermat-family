module

public import Proofs.Beal.VariableOrbitMomentFields
public import Proofs.Beal.VariableSplitTameArithmetic
import Mathlib.Tactic

/-! # Place chains in a degree-q field killing a signed class -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPlaceChain
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableCover VariableLocalization VariableCusp
open VariableOrbitBranchUnit VariableOrbitSevenVirtual
open VariableOrbitBranchAction (cl)
open VariableOrbitSymbolAction (act)
open VariableOrbitCubicTransfer (Detects)
open VariableOrbitDefectAverage (Weights)
open VariableOrbitPairFields (supported)
open VariableOrbitWordTransfer (word)
open VariableSplitTameArithmetic (Blocked)
open VariableSplitTameLine (OnLine)
open VariableSplitTameSign (Good)

variable {p q n : ℕ} {k E K : Type*} {L : Type} [Field k] [Field E] [Field K]
    [Field L] [NumberField L] [Algebra k E] [Algebra E L] [Algebra k L] [IsScalarTower k E L]
    [CharZero E] [Fact p.Prime] [Fact q.Prime] {z : E}
    {ho : Odd p} {hz : IsPrimitiveRoot z p} {br : Branch}
    {c : PowerClasses q E} {i : Fin n → k →+* K}
local notation "e" => algebraMap E L
local notation "β" => beta p q z br
local notation "d" => cl q e (η q ho hz br)

/-- Data before choosing a detector. The place maps on the base are prescribed,
and only one lift into the common local field needs to be given. -/
structure Chain (L : Type) [Field L] [NumberField L] [Algebra E L] [Algebra k L]
    [IsScalarTower k E L] {z : E} (ho : Odd p) (hz : IsPrimitiveRoot z p) (br : Branch)
    (c : PowerClasses q E) (i : Fin n → k →+* K) where
  odd : Odd q
  different : p ≠ q
  τ : Gal(L/E)
  ρ : L ≃+* L
  J : L ≃+* L
  S : L ≃+* L
  f : L →+* K
  r : ℕ
  l : ℕ
  a : ℕ
  b : ℕ
  degree : Module.finrank E L=q
  nt : τ ≠ 1
  killed : powerMap q (algebraMap E L) c=1
  onBase : J.toRingHom.comp (algebraMap k L)=algebraMap k L
  neg : J (algebraMap E L (beta p q z br)) = -algebraMap E L (beta p q z br)
  place : ∀ j : Fin n, (f.comp (ρ^j.val).toRingHom).comp (algebraMap k L)=i j
  w : Weights q l a b
  rot : ρ (algebraMap E L z)=(algebraMap E L z)^2
  sz : S (algebraMap E L z)=algebraMap E L z
  ord : ∀ v, S^[l] v=v
  jr : Function.Commute J ρ
  sr : Function.Commute S ρ
  js : Function.Commute J S
  tr : ∀ v, τ (ρ v)=ρ (τ^[r] v)
  cop : r.Coprime q
  ts : ∀ v, τ (S v)=S (τ^[b] v)
  stable : ∀ v, powerMap q f v=1 → powerMap q f (act q S v)=1

namespace Chain
variable (C : Chain L ho hz br c i)

def Detection (y : PowerClasses q L) : Prop :=
  Detects (F:=PowerClasses q K) (act q C.τ.toRingEquiv) (act q C.J) (act q C.S)
    (powerMap q C.f) (· ∈ supported p q L) C.b y

def projected (u : List (ℕ × ℤ)) := word (act q C.ρ) (cl q e (H hz)) u

omit [NumberField L] [Fact q.Prime] in
theorem branchValue : ((Units.map (e).toMonoidHom (η q ho hz br) : Lˣ):L) =
    ((2*e β)⁻¹)^2 := by
  change e (((2*β)⁻¹)^2)=_
  rw [map_pow,map_inv₀,map_mul,map_ofNat]

omit [Fact q.Prime] in
theorem block (refute : ∀ (x : PowerClasses q L) (t : ℤ),
    Good q (e β) C.J.toRingHom d x → ¬(q:ℤ) ∣ t → act q C.τ.toRingEquiv x/x=d^t →
    (∀ j < n, OnLine q (C.f.comp (C.ρ^j).toRingHom) x d) → False) :
    Blocked (K:=fun _ => K) q β i c := by
  let v : Lˣ := Units.map (e).toMonoidHom (η q ho hz br)
  refine ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,C.τ,C.J.toRingHom,v,fun j => C.f.comp (C.ρ^j.val).toRingHom,
    C.degree,C.nt,C.killed,C.onBase,C.neg,branchValue (ho:=ho) (hz:=hz) (br:=br) (q:=q) (L:=L),C.place,?_⟩
  rintro ⟨x,t,ht,eq,good,lines⟩
  exact refute x t good ht eq (fun j hj => lines ⟨j,hj⟩)

#print axioms branchValue
#print axioms block

end Chain

end
end Proofs.Beal.VariableOrbitPlaceChain
