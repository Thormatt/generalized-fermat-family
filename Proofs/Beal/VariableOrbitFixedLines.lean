module

public import Proofs.Beal.VariableOrbitFixedTransfer
public import Proofs.Beal.VariableOrbitLastBlock
import Mathlib.Tactic

/-! # Local offsets and branch terms at the last possible division -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitFixedLines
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

open VariableOrbitLastPreimage (Restrict)
open VariableOrbitUnitQuotient (Modulo)
open VariableOrbitQuotientTransfer (Valid)
open VariableOrbitPairFields (fixed preserve relative period member)

/-- Includes the case b=a=1 and S commuting with τ. -/
structure Data (L : Type) [Field L] [NumberField L] [Algebra E L] [Algebra k L]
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
  w : VariableOrbitFixedAverage.Character q l a b
  rot : ρ (algebraMap E L z)=(algebraMap E L z)^2
  sz : S (algebraMap E L z)=algebraMap E L z
  ord : ∀ v, S^[l] v=v
  jr : Function.Commute J ρ
  sr : Function.Commute S ρ
  js : Function.Commute J S
  tr : ∀ v, τ (ρ v)=ρ (τ^[r] v)
  cop : r.Coprime q
  ts : ∀ v, τ (S v)=S (τ^[b] v)

variable (C : Data L ho hz br c i)

def projected (u : List (ℕ × ℤ)) := word (act q C.ρ) (cl q e (H hz)) u

omit [Fact q.Prime] in
theorem sign_fixed : act q C.J d=d := by
  apply VariableOrbitBranchAction.rotate
  change C.J (e (((2*β)⁻¹)^2)) = e (((2*β)⁻¹)^2)
  rw [map_pow,map_inv₀,map_mul,map_ofNat,map_pow,map_inv₀,map_mul,map_ofNat,C.neg,
    mul_neg,inv_neg,neg_sq]

omit [CharZero E] [Fact p.Prime] [Fact q.Prime] in
theorem local_mem (B : Subgroup (PowerClasses q K))
    (j : Fin n) {b : K} {t a : PowerClasses q K} {x : PowerClasses q L}
    (ht : t ∈ B) (ha : a ∈ B)
    (h : Restrict q b (e β) t a (C.f.comp (C.ρ^j.val).toRingHom) x) :
    powerMap q C.f ((act q C.ρ)^[j.val] x) ∈ B := by
  rw [VariableOrbitQuotientLine.iterated]
  rcases h with ⟨_,r,hr⟩ | ⟨_,r,hr⟩
  · rw [hr]
    exact B.mul_mem ha (B.zpow_mem ht r)
  · rw [hr]
    exact B.mul_mem (B.inv_mem ha) (B.zpow_mem ht r)

#print axioms sign_fixed
#print axioms local_mem

end
end Proofs.Beal.VariableOrbitFixedLines
