module

public import Proofs.Beal.VariableOrbitBernoulliReplay
import Mathlib.Tactic

/-! # Fifteen explicit residue classes for the seventh exponent -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBernoulliSeven
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitBernoulliNumerator (B)
open VariableOrbitBernoulliReplay (Clean)
open VariableOrbitSafeTrace (moment)
open VariableOrbitCompositeFamily (Tests)
open VariableOrbitJacobiInterior (Laws)
open VariableMultiples (Excluded)

def residues : Finset ℕ := {3,27,83,115,131,139,171,187,243,251,283,299,307,339,355}

theorem count : residues.card=15 := by decide

set_option maxHeartbeats 3400000 in
theorem admissible : ∀ a ∈ residues, a%8=3 ∧ Clean 7 a ∧ Nat.Coprime a 392 ∧ a≠19 := by
  decide +kernel

local instance primeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

variable {p : ℕ} [hp : Fact p.Prime] (lt : 7<p) (mod : p%8=3)
include lt mod

theorem trace : moment p 7 ≠ 0 := by
  have two : legendreSym p 2 = -1 := by
    rw [legendreSym.at_two (show p≠2 by omega),ZMod.χ₈_nat_eq_if_mod_eight,
      ite_eq_right (show p%2≠0 by omega),ite_eq_right (by omega)]
  have three := legendreSym.eq_one_or_neg_one p (a:=3) (by
    simpa only [Int.cast_ofNat,Nat.cast_ofNat] using (ZMod.natCast_eq_zero_iff 3 p).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  have five := legendreSym.eq_one_or_neg_one p (a:=5) (by
    simpa only [Int.cast_ofNat,Nat.cast_ofNat] using (ZMod.natCast_eq_zero_iff 5 p).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  have four : legendreSym p 4=1 := by
    rw [show (4:ℤ)=2*2 by decide,legendreSym.mul,two];norm_num
  have six : legendreSym p 6= -legendreSym p 3 := by
    rw [show (6:ℤ)=2*3 by decide,legendreSym.mul,two,neg_one_mul]
  unfold moment
  simp only [sum_range_succ,sum_range_zero,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,
    legendreSym.at_zero,legendreSym.at_one,two,four,six]
  rcases three with a|a <;> rcases five with b|b <;> rw [a,b] <;> decide

theorem long (ex : p≠19) (o : Odd (orderOf (7:ZMod p))) : 7≤orderOf (7:ZMod p) := by
  have dv := VariableOrbitRayShiftLarge.divides (p:=p) (q:=7)
  rw [Nat.cast_ofNat] at dv
  by_contra! low
  obtain ⟨k,hk⟩ := o
  have opt : orderOf (7:ZMod p)=1 ∨ orderOf (7:ZMod p)=3 ∨ orderOf (7:ZMod p)=5 := by omega
  rcases opt with e|e|e <;> rw [e] at dv
  · have := Nat.le_of_dvd (by decide) dv
    norm_num at this
    omega
  · change p∣18*19 at dv
    rcases hp.out.dvd_mul.mp dv with small|big
    · have := Nat.le_of_dvd (by decide) small
      have val : p=11 := by omega
      rw [val] at small
      exact (by decide : ¬11∣18) small
    · exact ex ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp big)
  · change p∣6*2801 at dv
    rcases hp.out.dvd_mul.mp dv with small|big
    · have := Nat.le_of_dvd (by decide) small;omega
    · have := (Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp big
      omega

omit mod in
theorem criterion (r : p%392∈residues) : Tests p 7 ↔ ¬ (7:ℤ)∣(B p 7).num := by
  obtain ⟨m,c,_,ex⟩ := admissible _ r
  have e : ((p%392 : ℕ) : ZMod (7^2)) = p := by
    rw [ZMod.natCast_eq_natCast_iff]
    exact (Nat.mod_modEq _ _).of_dvd (by decide)
  rw [e] at c
  have pm : p%8=3 := by omega
  exact VariableOrbitBernoulliReplay.exact_test (by decide) lt c (by omega) (trace lt pm)
    (long lt pm (by omega))

omit mod in
theorem integer (laws : Laws) (r : p%392∈residues)
    (ok : ¬ (7:ℤ)∣(B p 7).num) : Excluded p 7 :=
  VariableOrbitCompositeFamily.integer laws ((criterion lt r).mpr ok)

#print axioms count
#print axioms admissible
#print axioms trace
#print axioms long
#print axioms criterion
#print axioms integer

end
end Proofs.Beal.VariableOrbitBernoulliSeven
