module

public import Proofs.Beal.VariableOrbitOddStrongRead
public import Proofs.Beal.VariableOrbitOddCharacter
import Mathlib.Tactic

/-! # The full slope identity from the primitive prime valuations -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddStrongCross
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitOddStrongLocal (Good)
open VariableOrbitOddCharacter (Test)
section
open Polynomial NumberField
open VariableOrbitOddHarmonic (slope last)
open VariableOrbitOddHomogeneous (diff)
open VariableOrbitOddSlopeDegree (part)
open VariableOrbitOddMoment (digit Reads Power)
open VariableOrbitOddCanonical (index valid)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCMField K] [IsCyclotomicExtension {p} ℚ K]
    {z : K} (hz : IsPrimitiveRoot z p) (lt : q<p) (hl : 2<q)
    {R : Type*} [Field R] [Algebra (ZMod q) R] {a b A B : ℤ}
    (nz : (a:ZMod q) ≠ 0) (ea : a^q-a=q*A) (eb : b^q-b=q*B)
    (cop : IsCoprime a b) (sum : a^p+b^p≠0) (good : Good p q a b)

include hz lt hl nz ea eb cop sum good
theorem power {F : ℕ → ZMod q}
    (read : Reads R p (slope q a b) (last q a b A B) F) : Power R p F := by
  intro w hw
  have ann := VariableOrbitOddStrongRead.weighted hz hw lt hl cop sum good
    (VariableOrbitOddHomogeneous.cross ea eb)
  refine Eq.trans (Finset.sum_congr rfl ?_) ann
  intro i _
  have prim := hw.pow_of_coprime (index i) (ZMod.val_coe_unit_coprime i⁻¹)
  have den := VariableOrbitOddResidue.nonzero hz prim lt cop
  exact congrArg (fun x => ((i:ZMod p).val:R)*x) ((read _ prim).trans
    (VariableOrbitOddNormalize.ratio nz (prim.ne_zero hp.out.ne_zero) den).symm)

end

open NumberField
open VariableOrbitOddMoment (Reads Power ZeroDigit)
open VariableOrbitOddHomogeneous (fermat)
open VariableOrbitOddHarmonic (last slope)
open VariableOrbitOddReady (Cross)
open VariableSlope (crossDifference)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {R : Type*} [Field R] [Algebra (ZMod q) R]

variable (lt : q<p) (hl : 2<q) (test : Test R p q)

include lt hl test
theorem first {a b : ℤ} (nz : (a:ZMod q) ≠ 0)
    (cop : IsCoprime a b) (sum : a^p+b^p≠0) (good : Good p q a b) :
    crossDifference q a b = 0 := by
  let K := CyclotomicField p ℚ
  let _ : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  let _ := IsCyclotomicExtension.Rat.isCMField K (S:={p}) ⟨p,rfl,by omega⟩
  have hz := IsCyclotomicExtension.zeta_spec p ℚ K
  obtain ⟨A,ea⟩ := fermat q a
  obtain ⟨B,eb⟩ := fermat q b
  apply VariableOrbitOddExceptional.cross (hq.out.odd_of_ne_two hl.ne') nz ea eb
  exact test _ _ fun _ => power hz lt hl nz ea eb cop sum good


theorem cross {a b : ℤ} (cop : IsCoprime a b) (sum : a^p+b^p≠0)
    (good : Good p q a b) : crossDifference q a b = 0 := by
  by_cases nz : (a:ZMod q) ≠ 0
  · exact first lt hl test nz cop sum good
  have nb : (b:ZMod q) ≠ 0 := by
    intro z
    obtain ⟨u,v,h⟩ := cop.intCast (R:=ZMod q)
    simp [not_ne_iff.mp nz,z] at h
  have eq := first lt hl test nb cop.symm (by rw [add_comm];exact sum) good.swap
  exact sub_eq_zero.mpr (sub_eq_zero.mp eq).symm

#print axioms power
#print axioms first
#print axioms cross

end
end Proofs.Beal.VariableOrbitOddStrongCross
