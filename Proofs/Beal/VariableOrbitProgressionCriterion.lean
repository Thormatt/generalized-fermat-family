module

public import Proofs.Beal.VariableOrbitProgressionInfinite
public import Proofs.Beal.VariableOrbitProgressionPolynomial
import Mathlib.Tactic

/-! # One remaining polynomial gcd on infinitely many explicitly constrained prime conductors -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProgressionCriterion
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial
open VariableOrbitProgressionFamily (Automatic Linear)
open VariableOrbitProgressionPolynomial (F exact_test)
open VariableOrbitRayScalarChoice (residue red)
open VariableOrbitJacobiInterior (Laws)
open VariableMultiples (Excluded)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

def Domain (p q : ℕ) [Fact p.Prime] [Fact q.Prime] : Prop :=
  Automatic p q ∧ p%8=7 ∧ (p:ZMod (q^2))=residue q

def Pass (p q : ℕ) [Fact p.Prime] [Fact q.Prime] : Prop :=
  ∃ g : (ZMod p)ˣ, IsCoprime (F q g) (X^(p-1)-1)

theorem criterion (h : Domain p q) : Pass p q ↔ Linear p q := by
  have big := h.1.large
  have gt : 2<q := by omega
  exact exact_test h.1.lt (red gt h.2.2) (hq.out.odd_of_ne_two gt.ne')

theorem infinite (large : 5≤q) (nw : (2:ZMod (q^2))^(q-1) ≠ 1) :
    {p : ℕ | ∃ _ : Fact p.Prime, Domain p q}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro n
  obtain ⟨p,hp,gt,mod,cls,a⟩ := VariableOrbitProgressionInfinite.unbounded large nw n
  exact ⟨p,⟨hp,a,mod,cls⟩,gt⟩

/-- This conclusion also covers other conductor patterns giving Automatic and p ≡ −1. -/
theorem general (laws : Laws) (a : Automatic p q) (cls : (p:ZMod q)= -1)
    (ok : Pass p q) : Excluded p q := by
  have big := a.large
  have odd := hq.out.odd_of_ne_two (by omega)
  intro x y z
  exact VariableOrbitProgressionFamily.integer laws a ((exact_test a.lt cls odd).mp ok)

theorem integer (laws : Laws) (h : Domain p q) (ok : Pass p q) : Excluded p q :=
  VariableOrbitProgressionFamily.integer laws h.1 ((criterion h).mp ok)

theorem multiples (laws : Laws) (h : Domain p q) (ok : Pass p q)
    {A W C x y z : ℕ} (sa : A≠0) (sb : W≠0) (sc : C≠0)
    (sig : (p ∣ x ∧ p ∣ y ∧ q ∣ z) ∨ (q ∣ x ∧ p ∣ y ∧ p ∣ z) ∨
      (p ∣ x ∧ q ∣ y ∧ p ∣ z))
    (eq : A^x + W^y = C^z) : 1 < Finset.gcd {A,W,C} id :=
  VariableOrbitProgressionFamily.multiples laws h.1 ((criterion h).mp ok) sa sb sc sig eq

/-- The unproved hypothesis here is exactly the infinitude of good gcds
within Domain. The previous infinitude theorem supplies Domain only. -/
theorem transfer (laws : Laws)
    (many : {p : ℕ | ∃ _ : Fact p.Prime, Domain p q ∧ Pass p q}.Infinite) :
    {p : ℕ | p.Prime ∧ Excluded p q}.Infinite := by
  apply many.mono
  rintro p ⟨hp,h,ok⟩
  exact ⟨hp.out,integer laws h ok⟩

#print axioms criterion
#print axioms infinite
#print axioms general
#print axioms integer
#print axioms multiples
#print axioms transfer

end
end Proofs.Beal.VariableOrbitProgressionCriterion
