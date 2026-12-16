module

public import Proofs.Beal.VariableOrbitOddStrongIdeal
public import Proofs.Beal.VariableOrbitOddCanonical
import Mathlib.Tactic

/-! # Canonical Jacobi power from primitive-divisor data -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddStrongCanonical
open Finset NumberField VariableClassAction VariableOrbitOddStrongLocal
open VariableOrbitOddCanonical (index labels weight injective at_index)
open VariableOrbitRaySlopeCharacter (aut root)
open VariableOrbitRayQuotientAction (X)
open VariableOrbitOddRelation (of_relation)
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {p} ℚ K] {z : K} (hz : IsPrimitiveRoot z p)
    {a b : ℤ}
local notation "U" => (ZMod p)ˣ

include hz

theorem power_of_ne (hpo : 2<p) (ne : q≠p) (hl : 2<q)
    (hab : IsCoprime a b) (nz : a^p+b^p≠0) (good : Good p q a b) :
    ∃ y : K, ∏ i ∈ labels p, X a b (z^i) ^ weight p i = y^q := by
  have op := hp.out.odd_of_ne_two hpo.ne'
  have oq := hq.out.odd_of_ne_two hl.ne'
  have cop := (Nat.coprime_primes hq.out hp.out).mpr ne
  obtain ⟨I,hr⟩ := VariableOrbitOddStrongIdeal.root hz op oq.pos.ne' hab nz good
  have ann := VariableOrbitJacobiFull.annihilate hz hpo oq.pos.ne' hab hr
  let σ (n : ℕ) := aut K (Function.invFun (index (p:=p)) n)⁻¹
  have hσ (i : U) : σ (index i) = aut K i⁻¹ := by
    unfold σ
    rw [Function.leftInverse_invFun injective i]
  have eq : (∏ i ∈ labels p, action K (σ i) (ClassGroup.mk K I) ^ weight p i) = 1 := by
    rw [labels,prod_image injective.injOn]
    simp only [at_index,hσ]
    exact ann
  obtain ⟨y,hy⟩ := of_relation hz hpo oq cop (labels p) σ (weight p)
    (VariableOrbitOddStrongIdeal.nonzero hz op nz) hr eq
  refine ⟨y,Eq.trans ?_ hy⟩
  apply prod_congr rfl
  intro i hi
  obtain ⟨u,_,rfl⟩ := mem_image.mp hi
  rw [hσ,root hz]
  rfl

theorem power (lt : q<p) (hl : 2<q)
    (hab : IsCoprime a b) (nz : a^p+b^p≠0) (good : Good p q a b) :
    ∃ y : K, ∏ i ∈ labels p, X a b (z^i) ^ weight p i = y^q :=
  power_of_ne hz (hl.trans lt) lt.ne hl hab nz good

#print axioms power_of_ne
#print axioms power

end
end Proofs.Beal.VariableOrbitOddStrongCanonical
