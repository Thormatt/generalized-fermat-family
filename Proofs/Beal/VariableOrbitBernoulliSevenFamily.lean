module

public import Proofs.Beal.VariableOrbitBernoulliSeven
import Mathlib.Tactic

/-! # Infinite prime candidates and an exact conditional transfer on fifteen lines -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBernoulliSevenFamily
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitBernoulliNumerator (B)
open VariableOrbitBernoulliSeven (residues admissible criterion)
open VariableOrbitCompositeFamily (Tests)
open VariableOrbitJacobiInterior (Laws)
open VariableMultiples (Excluded)

def Primes (a : ℕ) : Set ℕ := {p | 7<p ∧ Nat.Prime p ∧ p%392=a}

def Regular (a : ℕ) : Set ℕ :=
  {p | 7<p ∧ p%392=a ∧ ∃ h : Nat.Prime p,
    let _ : Fact p.Prime := ⟨h⟩
    ¬ (7:ℤ) ∣ (B p 7).num}

def Passing (a : ℕ) : Set ℕ :=
  {p | 7<p ∧ p%392=a ∧ ∃ h : Nat.Prime p,
    let _ : Fact p.Prime := ⟨h⟩
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    Tests p 7}

variable {a : ℕ} (ha : a∈residues)
include ha

theorem primes : (Primes a).Infinite := by
  have cop := (admissible _ ha).2.2.1
  have small : a<392 := (show ∀ b ∈ residues, b<392 by decide) a ha
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨p,lt,pr,eq⟩ := Nat.forall_exists_prime_gt_and_modEq (max N 7) (by decide) cop
  change p%392=a%392 at eq
  rw [Nat.mod_eq_of_lt small] at eq
  exact ⟨p,⟨by omega,pr,eq⟩,by omega⟩

theorem exact_set : Passing a = Regular a := by
  ext p
  simp only [Passing,Regular,Set.mem_ofPred_eq]
  apply and_congr_right
  intro lt
  apply and_congr_right
  intro eq
  apply exists_congr
  intro pr
  let _ : Fact p.Prime := ⟨pr⟩
  exact criterion lt (eq.symm ▸ ha)

theorem transfer (laws : Laws) (many : (Regular a).Infinite) :
    {p | p∈Primes a ∧ Excluded p 7}.Infinite := by
  apply many.mono
  rintro p ⟨lt,eq,pr,ok⟩
  let _ : Fact p.Prime := ⟨pr⟩
  exact ⟨⟨lt,pr,eq⟩,VariableOrbitBernoulliSeven.integer lt laws (eq.symm ▸ ha) ok⟩

theorem line (laws : Laws) :
    (Primes a).Infinite ∧ Passing a = Regular a ∧
      ((Regular a).Infinite → {p | p∈Primes a ∧ Excluded p 7}.Infinite) :=
  ⟨primes ha,exact_set ha,transfer ha laws⟩

#print axioms primes
#print axioms exact_set
#print axioms transfer
#print axioms line

end
end Proofs.Beal.VariableOrbitBernoulliSevenFamily
