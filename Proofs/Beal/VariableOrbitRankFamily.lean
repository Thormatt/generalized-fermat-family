module

public import Proofs.Beal.VariableOrbitRankTests
public import Proofs.Beal.VariableOrbitRankExceptional
public import Proofs.Beal.VariableOrbitCompositeFamily
import Mathlib.Tactic

/-! # A two-law criterion using only the base and real rows and a rank bound -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankFamily
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField
open VariableOrbitRankArithmetic (Preliminary Tests)
open VariableOrbitRankAudit (count)
open VariableOrbitRankCriterion (numerator)
open VariableOrbitRayAuxArtin (Laws)
open VariableOrbitBernoulliFinite (row)
open VariableOrbitUniversalAlgebra (P)
open VariableMultiples (Excluded)
set_option maxHeartbeats 6800000
set_option maxRecDepth 9200
set_option synthInstance.maxHeartbeats 220000
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

open VariableOrbitRankExceptional (Pass RealLoss RankLoss NumeratorLoss)
open VariableOrbitRankPreliminary (candidates)
open VariableOrbitJacobiFamily (positive root)
open VariableOrbitCompositeFamily (primitive_generator)
local notation "B" => CyclotomicField p ℚ
local notation "E" => CyclotomicField (p*q) ℚ
local instance cyclo (n : ℕ) [NeZero n] :
    IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
  CyclotomicField.isCyclotomicExtension n ℚ
variable (laws : Laws)
include laws

theorem integer (t : Tests p q) : Excluded p q := by
  let _ := IsCyclotomicExtension.Rat.isCMField B (S:={p}) ⟨p,rfl,t.h.odd⟩
  obtain ⟨w,hw⟩ := root t.h
  obtain ⟨g,gen⟩ := primitive_generator q
  have ord := (GaloisField.finrank q (positive t.h).ne').symm
  intro a b c nz prim
  exact VariableOrbitRankTests.signed E (IsCyclotomicExtension.zeta_spec p ℚ B)
    hw ord gen laws t.toPreliminary t.real t.rank nz prim

theorem square (a : Preliminary p q) (real : row p q (q-1) ∣ P p q)
    (test : ¬ q^2 ∣ numerator E a.h) : Excluded p q := by
  intro x y z nz prim
  exact integer laws (Tests.of_numerator a real test) nz prim

theorem multiples (t : Tests p q) {A D C x y z : ℕ} (ha : A≠0) (hd : D≠0) (hc : C≠0)
    (sig : (p ∣ x ∧ p ∣ y ∧ q ∣ z) ∨ (q ∣ x ∧ p ∣ y ∧ p ∣ z) ∨
      (p ∣ x ∧ q ∣ y ∧ p ∣ z)) (eq : A^x + D^y = C^z) : 1 < Finset.gcd {A,D,C} id :=
  VariableMultiples.multiples (p:=p) (q:=q) (fun nz prim => integer laws t nz prim)
    (hp.out.odd_of_ne_two t.h.odd.ne') ha hd hc sig eq

omit hp hq in
theorem pass (t : Pass p q) : Excluded p q := by
  obtain ⟨hp',hq',tests⟩ := t
  intro x y z nz prim
  exact integer laws tests nz prim

omit hp hq in
theorem obstruction {M N s r X : ℕ} (hx : (p,q) ∈ candidates M N s r X)
    (fails : ¬ Excluded p q) :
    RealLoss p q ∨ (RankLoss p q ∧ NumeratorLoss p q) := by
  have h : ¬ Pass p q := fun t => fails (by intro x y z nz prim;exact pass laws t nz prim)
  rcases (VariableOrbitRankExceptional.iff_loss hx).mp h with e|e
  · exact .inl e
  exact .inr ⟨e,VariableOrbitRankExceptional.rank_loss hx e⟩

#print axioms integer
#print axioms square
#print axioms multiples
#print axioms pass
#print axioms obstruction

end
end Proofs.Beal.VariableOrbitRankFamily
