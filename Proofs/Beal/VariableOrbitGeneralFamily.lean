module

public import Proofs.Beal.VariableOrbitGeneralTrace
public import Proofs.Beal.VariableOrbitUniversalRegular
import Mathlib.Tactic

/-! # A short criterion for arbitrary residues of a safe prime -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitGeneralFamily
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField
open VariableOrbitUniversalLocal (Sieve)
open VariableOrbitUniversalRegular (factor Check)
open VariableOrbitCompositeFamily (Tests)
open VariableOrbitJacobiInterior (Laws)
open VariableMultiples (Excluded)
local instance cyclo (n : ℕ) [NeZero n] : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
  CyclotomicField.isCyclotomicExtension n ℚ
open VariableOrbitUniversalTrace (Pass)
open VariableOrbitProgressionDeterminant (D)
open VariableOrbitSafeTrace (moment)
variable {p q r : ℕ} [hp : Fact p.Prime] [hr : Fact r.Prime] [hq : Fact q.Prime]
    (safe : p=2*r+1) (ro : Odd r) (ord : orderOf (q:ZMod r)=r-1)
    (large : q<p) (odd : Odd q)
local notation "hv" => IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)
variable {g : ZMod q} (hg : IsPrimitiveRoot g (q-1))

def Short (p : ℕ) [Fact p.Prime] (o : Odd q) (x : ZMod q) : Prop :=
  legendreSym q (-(p:ℤ))=1 ∧ moment p q≠0 ∧ ¬ (q:ℤ) ∣ D p o x

include safe ro ord large odd hg

theorem criterion : Tests p q ↔ Sieve hv q ∧ Short p odd g := by
  have high : 5≤p := by have := hr.out.two_le;omega
  have d := VariableOrbitUniversalBound.domain high large.ne' odd (Or.inl large)
  rw [VariableOrbitUniversalBound.criterion d,
    VariableOrbitGeneralTrace.criterion safe ro ord large odd hg,Short]

theorem regular : Check p q ↔ factor p q≠0 ∧ Short p odd g := by
  rw [VariableOrbitUniversalRegular.exact_test,
    VariableOrbitGeneralTrace.criterion safe ro ord large odd hg,Short]

theorem tests (nz : factor p q≠0) (ok : Short p odd g) : Tests p q := by
  have high : 5≤p := by have := hr.out.two_le;omega
  have d := VariableOrbitUniversalBound.domain high large.ne' odd (Or.inl large)
  exact VariableOrbitUniversalRegular.tests d
    ((regular safe ro ord large odd hg).mpr ⟨nz,ok⟩)

theorem integer (laws : Laws) (nz : factor p q≠0) (ok : Short p odd g) : Excluded p q :=
  VariableOrbitCompositeFamily.integer laws (tests safe ro ord large odd hg nz ok)

theorem multiples (laws : Laws) (nz : factor p q≠0) (ok : Short p odd g)
    {A W C x y z : ℕ} (sa : A≠0) (sb : W≠0) (sc : C≠0)
    (sig : (p ∣ x ∧ p ∣ y ∧ q ∣ z) ∨ (q ∣ x ∧ p ∣ y ∧ p ∣ z) ∨
      (p ∣ x ∧ q ∣ y ∧ p ∣ z))
    (eq : A^x + W^y = C^z) : 1 < Finset.gcd {A,W,C} id :=
  VariableOrbitCompositeFamily.multiples laws (tests safe ro ord large odd hg nz ok)
    sa sb sc sig eq

#print axioms criterion
#print axioms regular
#print axioms tests
#print axioms integer
#print axioms multiples

end
end Proofs.Beal.VariableOrbitGeneralFamily
