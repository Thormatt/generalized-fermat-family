module

public import Proofs.Beal.VariableOrbitFilteredScalar
public import Proofs.Beal.VariableOrbitGeneralJoin
import Mathlib.Tactic

/-! # Combined value for the normalized regular criterion -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitFilteredCriterion
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial
open VariableAwaySlope (Normalized)
open VariableOrbitUniversalJoin (modulus)
open VariableOrbitUniversalTrace (test Pass)
open VariableOrbitUniversalRegular (factor)
open VariableOrbitFilteredScalar (scalar exact_test)
open VariableOrbitCompositeFamily (Tests)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "U" => (ZMod p)ˣ

/-- This value keeps the exceptional lines available for separate sieving. -/
def bare (q : ℕ) [Fact q.Prime] (g : U) : ZMod q :=
  scalar p q * resultant (modulus p q) (test q g)

def value (q : ℕ) [Fact q.Prime] (g : U) : ZMod q :=
  scalar p q * factor p q * resultant (modulus p q) (test q g)

theorem factorization (g : U) : value q g = factor p q * bare q g := by
  rw [value,bare,mul_comm (scalar p q),mul_assoc]

variable (large : 5≤p) (ne : p≠q) (odd : Odd q)
include large ne odd

theorem bare_criterion (g : U) :
    bare q g≠0 ↔ orderOf g=p-1 ∧ (p<q → Normalized p q) ∧ Pass p q := by
  have h : VariableAwayFields.Range p q := ⟨ne.symm,by omega⟩
  have po := hp.out.odd_of_ne_two (by omega)
  rw [bare,mul_ne_zero_iff,VariableOrbitGeneralJoin.kernel h odd g,exact_test ne po odd]
  exact and_left_comm

theorem criterion (g : U) :
    value q g≠0 ↔ orderOf g=p-1 ∧ factor p q≠0 ∧ (p<q → Normalized p q) ∧ Tests p q := by
  have h : VariableAwayFields.Range p q := ⟨ne.symm,by omega⟩
  rw [factorization,mul_ne_zero_iff,bare_criterion large ne odd g,VariableOrbitUniversalFamily.criterion]
  constructor
  · rintro ⟨nz,gen,sl,ok⟩
    refine ⟨gen,nz,sl,large,h,odd,fun lt => VariableAwaySlope.sound (sl lt) odd,?_,ok⟩
    rw [VariableOrbitUniversalRegular.factor,mul_ne_zero_iff,mul_ne_zero_iff] at nz
    exact ⟨fun e => (nz.1.1 e).elim,fun e => (nz.1.2 e).elim,fun e => (nz.2 e).elim⟩
  rintro ⟨gen,nz,sl,ok⟩
  exact ⟨nz,gen,sl,ok.gcd⟩

theorem tests {g : U} (ok : value q g≠0) : Tests p q :=
  ((criterion large ne odd g).mp ok).2.2.2

#print axioms factorization
#print axioms bare_criterion
#print axioms criterion
#print axioms tests

end
end Proofs.Beal.VariableOrbitFilteredCriterion
