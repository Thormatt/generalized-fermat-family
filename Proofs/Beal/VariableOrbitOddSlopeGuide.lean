module

public import Proofs.Beal.VariableOrbitOddJacobi
public import Proofs.Beal.VariableOrbitOddDefect
public import Proofs.Beal.VariableOrbitOddSixth
import Mathlib.Tactic

/-! # Exact finite slope certificate allowing a nontrivial first odd gcd -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddSlopeGuide
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField Polynomial
open VariableOrbitOddDefect (defect criterion)
open VariableSlope (crossDifference)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {g : (ZMod p)ˣ} (hg : orderOf g = p-1)

/-- A small quotient of the residue group may still support odd class
characters. Only the size of its kernel matters for this slope test. -/
def Period (p q : ℕ) [Fact p.Prime] [Fact q.Prime] : Prop :=
  ∃ (g : (ZMod p)ˣ) (d : ℕ), orderOf g = p-1 ∧
    defect q g ∣ X^d-1 ∧ 2*q < (p-1)/Nat.gcd (p-1) d

theorem slope (lt : q<p) (large : 2<q) (period : Period p q)
    {a b c : ℤ} (hgcd : Int.gcd (Int.gcd a b) c = 1)
    (he : a^p+b^p=c^q) (hc : c≠0) :
    crossDifference q a b = 0 := by
  obtain ⟨g,d,gen,dv,size⟩ := period
  obtain ⟨L,t⟩ := (criterion (by omega) (hq.out.odd_of_ne_two large.ne') gen lt.ne' d).mpr dv
  let K := CyclotomicField p ℚ
  let _ : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  let _ := IsCyclotomicExtension.Rat.isCMField K (S:={p}) ⟨p,rfl,by omega⟩
  apply VariableOrbitOddJacobi.slope (IsCyclotomicExtension.zeta_spec p ℚ K)
    lt large t hgcd he hc
  rwa [orderOf_inv,orderOf_pow,gen]

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

include hg
theorem six (size : 14 < (p-1)/Nat.gcd (p-1) 6)
    (small : defect 7 g ∣ X^3+1) : Period p 7 :=
  ⟨g,6,hg,VariableOrbitOddSixth.sixth small,size⟩

theorem low (size : 14 < (p-1)/Nat.gcd (p-1) 6)
    (odd : Odd ((p-1)/2)) (cop : ¬7 ∣ (p-1)/2)
    (small : (defect 7 g).natDegree ≤ 2) : Period p 7 :=
  six hg size (VariableOrbitOddSixth.cubic odd cop (gcd_dvd_left _ _) small)

#print axioms slope
#print axioms six
#print axioms low

end
end Proofs.Beal.VariableOrbitOddSlopeGuide
