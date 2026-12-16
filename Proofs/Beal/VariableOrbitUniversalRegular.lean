module

public import Proofs.Beal.VariableOrbitUniversalBound
import Mathlib.Tactic

/-! # The nonexceptional family requires one polynomial gcd -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitUniversalRegular
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial NumberField
open VariableOrbitRayShiftScalar (fermat)
open VariableOrbitUniversalTrace (Pass test)
open VariableOrbitUniversalJoin (modulus)
open VariableOrbitUniversalBound (Domain)
open VariableOrbitCompositeFamily (Tests)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "Q" => ZMod q
local notation "U" => (ZMod p)ˣ

/-- The three excluded lines share the same origin. -/
def factor (p q : ℕ) : ZMod q :=
  (fermat 2 q:ZMod q)*fermat p q*(((p:ZMod q)-1)*fermat 2 q+(p:ZMod q)*fermat p q)

def G (q : ℕ) [Fact q.Prime] (g : U) : (ZMod q)[X] :=
  C (factor p q)*test q g

def Check (p q : ℕ) [Fact p.Prime] [Fact q.Prime] : Prop :=
  ∃ g : (ZMod p)ˣ, normalize (EuclideanDomain.gcd (G q g) (modulus p q))=1

theorem exact_test : Check p q ↔ factor p q ≠ 0 ∧ Pass p q := by
  by_cases zero : factor p q=0
  · constructor
    · rintro ⟨g,t⟩
      rw [normalize_eq_one,EuclideanDomain.gcd_isUnit_iff,G,zero,C_0,zero_mul,
        isCoprime_zero_left] at t
      have u := t.map (evalRingHom (1:Q))
      simp [modulus] at u
    exact fun t => (t.1 zero).elim
  have unit := (isUnit_iff_ne_zero.mpr zero).map (C (R:=ZMod q))
  rw [and_iff_right zero,Check,Pass]
  exact exists_congr fun _ => by
    rw [G,normalize_eq_one,EuclideanDomain.gcd_isUnit_iff,isCoprime_mul_unit_left_left unit,
        normalize_eq_one,EuclideanDomain.gcd_isUnit_iff]

theorem criterion (d : Domain p q) : Check p q ↔ factor p q ≠ 0 ∧ Tests p q := by
  rw [exact_test,VariableOrbitUniversalBound.criterion d]
  constructor
  · rintro ⟨nz,t⟩
    refine ⟨nz,?_,t⟩
    rw [factor,mul_ne_zero_iff,mul_ne_zero_iff] at nz
    exact ⟨fun e => (nz.1.1 e).elim,fun e => (nz.1.2 e).elim,fun e => (nz.2 e).elim⟩
  exact fun t => ⟨t.1,t.2.2⟩

theorem tests (d : Domain p q) (ok : Check p q) : Tests p q :=
  ((criterion d).mp ok).2

#print axioms exact_test
#print axioms criterion
#print axioms tests

end
end Proofs.Beal.VariableOrbitUniversalRegular
