module

public import Proofs.Beal.VariableOrbitGeneralResultant
public import Proofs.Beal.VariableOrbitUniversalRegular
import Mathlib.Tactic

/-! # One prime-field value for the regular family in either order -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitGeneralJoin
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial
open VariableOrbitUniversalJoin (modulus)
open VariableOrbitUniversalTrace (test Pass)
open VariableOrbitUniversalRegular (factor)
open VariableOrbitGeneralResultant (scalar)
open VariableOrbitCompositeFamily (Tests)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "U" => (ZMod p)ˣ

def value (q : ℕ) [Fact q.Prime] (g : U) : ZMod q :=
  scalar p q * factor p q * resultant (modulus p q) (test q g)

theorem kernel (h : VariableAwayFields.Range p q) (odd : Odd q) (g : U) :
    resultant (modulus p q) (test q g) ≠ 0 ↔ orderOf g=p-1 ∧ Pass p q := by
  have mon : (modulus p q).Monic := by
    refine Monic.mul ?_ (cyclotomic.monic p _)
    simpa only [C_1] using monic_X_pow_sub_C (1:ZMod q) (Nat.sub_pos_of_lt hp.out.one_lt).ne'
  rw [←isUnit_iff_ne_zero,isUnit_resultant_iff_isCoprime mon,isCoprime_comm,
    ←EuclideanDomain.gcd_isUnit_iff,←normalize_eq_one,
    VariableOrbitUniversalTrace.gcd_criterion h odd,
    VariableOrbitUniversalTrace.exact_test h odd]
  simp only [and_assoc]

variable (large : 5≤p) (ne : p≠q) (odd : Odd q)
include large ne odd

theorem criterion (g : U) :
    value q g≠0 ↔ orderOf g=p-1 ∧ scalar p q≠0 ∧ factor p q≠0 ∧ Tests p q := by
  have h : VariableAwayFields.Range p q := ⟨ne.symm,by omega⟩
  rw [value,mul_ne_zero_iff,mul_ne_zero_iff,kernel h odd g,VariableOrbitUniversalFamily.criterion]
  constructor
  · rintro ⟨⟨sl,nz⟩,gen,ok⟩
    refine ⟨gen,sl,nz,large,h,odd,?_,?_,ok⟩
    · exact VariableOrbitGeneralResultant.sound ne (hp.out.odd_of_ne_two (by omega)) odd sl
    · rw [VariableOrbitUniversalRegular.factor,mul_ne_zero_iff,mul_ne_zero_iff] at nz
      exact ⟨fun e => (nz.1.1 e).elim,fun e => (nz.1.2 e).elim,fun e => (nz.2 e).elim⟩
  · rintro ⟨gen,sl,nz,ok⟩
    exact ⟨⟨sl,nz⟩,gen,ok.gcd⟩

theorem tests {g : U} (ok : value q g≠0) : Tests p q :=
  ((criterion large ne odd g).mp ok).2.2.2

#print axioms kernel
#print axioms criterion
#print axioms tests

end
end Proofs.Beal.VariableOrbitGeneralJoin
