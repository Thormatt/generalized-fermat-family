module

public import Proofs.Beal.VariableOrbitOddMomentPrimes
public import Proofs.Beal.VariableOrbitBernoulliSevenFamily
import Mathlib.Tactic

/-! # Scalar, initial slope and axis conditions on fifteen progressions -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentLines
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitBernoulliSeven (residues admissible)
open VariableOrbitBernoulliReplay (Clean)
open VariableOrbitUniversalScalar (axis diagonal ramified)
open VariableOrbitRayShiftScalar (fermat)
open VariableOrbitSlopeCarry (δ read)
open VariableOrbitBernoulliLocal (Axis)
open VariableOrbitOddReady (Cross)
open VariableSlope (ScalarTests)

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
variable {p : ℕ} [hp : Fact p.Prime] (lt : 7<p) (r : p%392 ∈ residues)
include r

omit hp in
theorem local_tests : Clean 7 p ∧ p%7≠1 ∧ p%8=3 ∧ p≠19 := by
  obtain ⟨m,c,_,ex⟩ := admissible _ r
  have e : ((p%392 : ℕ) : ZMod (7^2)) = p := by
    rw [ZMod.natCast_eq_natCast_iff]
    exact (Nat.mod_modEq _ _).of_dvd (by decide)
  rw [e] at c
  have ne := (show ∀ a ∈ residues, a%7≠1 by decide) _ r
  exact ⟨c,by omega,by omega,by omega⟩

include lt
theorem scalar : ScalarTests p 7 := by
  obtain ⟨⟨_,two,ax,ram⟩,ne,_,_⟩ := local_tests r
  have cop := (Nat.coprime_primes hp.out (by decide : Nat.Prime 7)).mpr lt.ne'
  have e : (p:ZMod (7^2))^7-p=(↑(7:ℕ):ZMod (7^2))*(p*fermat p 7) := by
    have eq : (p:ZMod (7^2))^7=(p:ZMod (7^2))^(7-1)*p := by
      rw [←pow_succ]
    rw [eq,VariableOrbitUniversalScalar.expansion cop hp.out.pos]; ring
  rw [read e,map_mul,map_natCast,map_natCast] at ax
  rw [read e,map_mul,map_natCast,map_natCast] at ram
  have cls : (p:ZMod 7)≠1 := by
    intro eq
    have a := congrArg ZMod.val eq
    rw [ZMod.val_natCast,ZMod.val_one] at a
    exact ne a
  refine ⟨(Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mp cop.symm,
    fun h => (mul_ne_zero_iff.mp ax).2 ((axis lt.ne').mp h),?_,?_⟩
  · intro h
    apply two
    apply (diagonal (by decide : Odd 7) cls).mp
    simpa [VariableScalarLift.EqualException] using h
  intro h
  apply ram
  apply (ramified lt.ne' (by decide : Odd 7)).mp
  simpa [VariableScalarLift.EqualException] using h

theorem lines : ScalarTests p 7 ∧ Cross p 7 ∧ Axis p 7 ∧
    7 ≤ orderOf (7:ZMod p) := by
  have s := scalar lt r
  obtain ⟨c,_,m,ex⟩ := local_tests r
  have a := (VariableOrbitBernoulliLarge.axis (by decide) lt (by omega)
    (VariableOrbitBernoulliSeven.trace lt m)).mpr
    (VariableOrbitBernoulliReplay.local_data lt c).1
  refine ⟨s,?_,a,VariableOrbitBernoulliSeven.long lt m ex
    (VariableOrbitBernoulliLocal.odd_order a)⟩
  intro a b c
  apply VariableOrbitOddMomentPrimes.scalar lt (Or.inr rfl) s

#print axioms scalar
#print axioms lines

end
end Proofs.Beal.VariableOrbitOddMomentLines
