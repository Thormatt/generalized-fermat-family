module

public import Proofs.Beal.VariableOrbitOddAntisymmetric
public import Proofs.Beal.VariableOrbitOddExceptional
public import Proofs.Beal.VariableOrbitOddReady
import Mathlib.Tactic

/-! # A slope criterion using one canonical Jacobi power at every primitive root -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddCharacter
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField
open VariableOrbitOddMoment (Reads Power ZeroDigit)
open VariableOrbitOddHomogeneous (fermat)
open VariableOrbitOddHarmonic (last slope)
open VariableOrbitOddReady (Cross)
open VariableSlope (crossDifference)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {R : Type*} [Field R] [Algebra (ZMod q) R]

def Test (R : Type*) [Field R] (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    [Algebra (ZMod q) R] : Prop :=
  ∀ l d : ZMod q, (∀ F, Reads R p l d F → Power R p F) → ZeroDigit l d

variable (lt : q<p) (hl : 2<q) (test : Test R p q)

include lt hl test
theorem first {a b c : ℤ} (nz : (a:ZMod q) ≠ 0)
    (hgcd : Int.gcd (Int.gcd a b) c = 1) (he : a^p+b^p=c^q) (hc : c≠0) :
    crossDifference q a b = 0 := by
  let K := CyclotomicField p ℚ
  let _ : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  let _ := IsCyclotomicExtension.Rat.isCMField K (S:={p}) ⟨p,rfl,by omega⟩
  have hz := IsCyclotomicExtension.zeta_spec p ℚ K
  obtain ⟨A,ea⟩ := fermat q a
  obtain ⟨B,eb⟩ := fermat q b
  apply VariableOrbitOddExceptional.cross (hq.out.odd_of_ne_two hl.ne') nz ea eb
  exact test _ _ fun _ => VariableOrbitOddAntisymmetric.power hz lt hl nz ea eb hgcd he hc

theorem cross : Cross p q := by
  intro a b c hgcd he hc
  by_cases nz : (a:ZMod q) ≠ 0
  · exact first lt hl test nz hgcd he hc
  have cop := VariableQuotient.coprime_inputs hp.out.ne_zero hgcd he
  have nb : (b:ZMod q) ≠ 0 := by
    intro z
    obtain ⟨u,v,h⟩ := cop.intCast (R:=ZMod q)
    simp [not_ne_iff.mp nz,z] at h
  have eq := first lt hl test nb (a:=b) (b:=a) (c:=c)
    (by rw [Int.gcd_comm b a];exact hgcd) (by rw [add_comm];exact he) hc
  exact sub_eq_zero.mpr (sub_eq_zero.mp eq).symm

omit test in
theorem from_readings
    (h : ∀ l d : ZMod q, ∃ F, Reads R p l d F ∧ (Power R p F → ZeroDigit l d)) :
    Cross p q := by
  apply cross (R:=R) lt hl
  intro l d f
  obtain ⟨F,read,g⟩ := h l d
  exact g (f F read)

#print axioms first
#print axioms cross
#print axioms from_readings

end
end Proofs.Beal.VariableOrbitOddCharacter
