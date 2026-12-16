module

public import Proofs.Beal.VariableOrbitOddRelation
import all Proofs.Beal.VariableQuotient
import Mathlib.Tactic

/-! # The canonical Jacobi product over every inverse label -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddCanonical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset NumberField VariableClassAction VariableQuotient
open VariableOrbitRaySlopeCharacter (aut root)
open VariableOrbitRayQuotientAction (X)
open VariableOrbitOddRelation (of_relation)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "U" => (ZMod p)ˣ

def index (i : U) : ℕ := ((i⁻¹ : U):ZMod p).val

theorem injective : Function.Injective (index (p:=p)) :=
  fun _ _ h => inv_injective (Units.ext (ZMod.val_injective _ h))

def labels (p : ℕ) [Fact p.Prime] : Finset ℕ := univ.image (index (p:=p))

def weight (p : ℕ) [Fact p.Prime] (n : ℕ) : ℕ :=
  ((Function.invFun (index (p:=p)) n : (ZMod p)ˣ) : ZMod p).val

theorem at_index (i : U) : weight p (index i) = (i:ZMod p).val := by
  rw [weight,Function.leftInverse_invFun injective i]

theorem valid (i : ℕ) (hi : i ∈ labels p) : i.Coprime p := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp hi
  exact ZMod.val_coe_unit_coprime u⁻¹

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {p} ℚ K] {z : K} (hz : IsPrimitiveRoot z p)

include hz in
theorem power (lt : q < p) (hl : 2<q)
    {a b c : ℤ} (hgcd : Int.gcd (Int.gcd a b) c = 1) (he : a^p+b^p=c^q) (hc : c≠0) :
    ∃ y : K, ∏ i ∈ labels p, X a b (z^i) ^ weight p i = y^q := by
  have hpo := hp.out.odd_of_ne_two (by omega)
  have odd := hq.out.odd_of_ne_two hl.ne'
  have cop := (Nat.coprime_primes hq.out hp.out).mpr lt.ne
  obtain ⟨I,hr,_,_⟩ := quotient_ideal hpo odd.pos.ne' hz hgcd he hc
  have ann := VariableOrbitJacobiFull.annihilate hz (by omega) odd.pos.ne'
    (coprime_inputs hp.out.ne_zero hgcd he) hr
  let σ (n : ℕ) := aut K (Function.invFun (index (p:=p)) n)⁻¹
  have hσ (i : U) : σ (index i) = aut K i⁻¹ := by
    unfold σ
    rw [Function.leftInverse_invFun injective i]
  have eq : (∏ i ∈ labels p, action K (σ i) (ClassGroup.mk K I) ^ weight p i) = 1 := by
    rw [labels,prod_image injective.injOn]
    simp only [at_index,hσ]
    exact ann
  obtain ⟨y,hy⟩ := of_relation hz (by omega) odd cop (labels p) σ (weight p)
    (VariableOrbitRayQuotientAction.nonzero hpo hz he hc) hr eq
  refine ⟨y,Eq.trans ?_ hy⟩
  apply prod_congr rfl
  intro i hi
  obtain ⟨u,_,rfl⟩ := mem_image.mp hi
  rw [hσ,root hz]
  rfl

#print axioms injective
#print axioms valid
#print axioms power

end
end Proofs.Beal.VariableOrbitOddCanonical
