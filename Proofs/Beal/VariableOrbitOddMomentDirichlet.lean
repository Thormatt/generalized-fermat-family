module

public import Proofs.Beal.VariableOrbitOddMomentLines
import Mathlib.Tactic

/-! # Infinite sets of unconditional slope and visibility successes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentDirichlet
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitOddReady (Cross)
open VariableOrbitBernoulliSeven (residues)
open VariableOrbitBernoulliSevenFamily (Primes primes)
open VariableOrbitOddMomentLines (lines)
open VariableSlope (ScalarTests)
open VariableOrbitUniversalCyclotomic (Visible)
open VariableOrbitBernoulliLocal (Axis odd_order)

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def Good (a : ℕ) : Set ℕ :=
  {p | p%392=a ∧ ∃ lt : 7<p, ∃ h : p.Prime,
    let _ : Fact p.Prime := ⟨h⟩
    ScalarTests p 7 ∧ Cross p 7 ∧ Axis p 7 ∧ 7 ≤ orderOf (7:ZMod p) ∧
      Visible (p:=p) (q:=7) ⟨lt.ne,by omega⟩ (by decide)}

theorem exact_set {a : ℕ} (ha : a∈residues) : Good a = Primes a := by
  ext p
  constructor
  · rintro ⟨e,lt,pr,_⟩
    exact ⟨lt,pr,e⟩
  rintro ⟨lt,pr,e⟩
  let _ : Fact p.Prime := ⟨pr⟩
  obtain ⟨s,c,ax,d⟩ := lines lt (e.symm ▸ ha)
  refine ⟨e,lt,pr,s,c,ax,d,?_⟩
  intro br w hw
  exact VariableOrbitRayShiftLarge.visible ⟨lt.ne,by omega⟩ br (by decide) hw (odd_order ax) d

theorem infinite {a : ℕ} (ha : a∈residues) : (Good a).Infinite :=
  (exact_set ha).symm ▸ primes ha

theorem five {a : ℕ} (small : a<25) (cop : Nat.Coprime a 25) (ne : a%5≠1)
    (ex : a≠24) :
    Set.Infinite {p : ℕ | p.Prime ∧ 5<p ∧ p%25=a ∧ Cross p 5} := by
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨p,lt,pr,eq⟩ := Nat.forall_exists_prime_gt_and_modEq (max N 5) (by decide) cop
  change p%25=a%25 at eq
  rw [Nat.mod_eq_of_lt small] at eq
  let _ : Fact p.Prime := ⟨pr⟩
  exact ⟨p,⟨pr,by omega,eq,VariableOrbitOddMomentPrimes.five
    (by omega) (by omega) (by omega)⟩,by omega⟩

theorem seven {a : ℕ} (small : a<49) (cop : Nat.Coprime a 49) (ne : a%7≠1)
    (ex : a≠48) :
    Set.Infinite {p : ℕ | p.Prime ∧ 7<p ∧ p%49=a ∧ Cross p 7} := by
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨p,lt,pr,eq⟩ := Nat.forall_exists_prime_gt_and_modEq (max N 7) (by decide) cop
  change p%49=a%49 at eq
  rw [Nat.mod_eq_of_lt small] at eq
  let _ : Fact p.Prime := ⟨pr⟩
  exact ⟨p,⟨pr,by omega,eq,VariableOrbitOddMomentPrimes.seven
    (by omega) (by omega) (by omega)⟩,by omega⟩

#print axioms five
#print axioms seven
#print axioms exact_set
#print axioms infinite

end
end Proofs.Beal.VariableOrbitOddMomentDirichlet
