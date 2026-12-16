module

public import Proofs.Beal.VariableOrbitOddStrongTests
import all Proofs.Beal.VariableSlope
import Mathlib.Tactic

/-! # A prime with multiplicity not divisible by the right exponent -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddStrongPrime
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitOddStrongLocal (Good)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] {a b : ℤ}

def Special (q : ℕ) (a b : ℤ) : Prop :=
  (q:ℤ)^2 ∣ a ∨ (q:ℤ)^2 ∣ b ∨ (q:ℤ)^2 ∣ a-b ∨ (q:ℤ)^2 ∣ a+b

def Witness (p q : ℕ) (n t : ℤ) : Prop :=
  ∃ r : ℕ, r.Prime ∧ r%p=1 ∧ (r:ℤ)∣n ∧ ¬(r:ℤ)∣t ∧ ¬q∣multiplicity (r:ℤ) n

theorem special_of_cross (hl : 2<q) (cop : IsCoprime a b)
    (hf : VariableSlope.crossDifference q a b = 0) : Special q a b := by
  have unit : (q:ZMod (q^2))*(a:ZMod (q^2)) ≠ 0 ∨ (q:ZMod (q^2))*(b:ZMod (q^2)) ≠ 0 := by
    have h : IsCoprime (a:ZMod q) (b:ZMod q) := cop.intCast
    simpa only [ne_eq,VariableSlope.red_zero,map_intCast] using h.ne_zero_or_ne_zero
  have h := VariableSlope.slope (hq.out.odd_of_ne_two hl.ne') unit hf
  rw [←(show (a:ZMod (q^2))-b=0 ↔ (a:ZMod (q^2))=b from sub_eq_zero),←Int.cast_sub,←Int.cast_add] at h
  simpa only [Special,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow] using h

theorem special (lt : q<p) (hl : 2<q) (hi : q≤7)
    (cop : IsCoprime a b) (sum : a^p+b^p≠0) (good : Good p q a b) : Special q a b :=
  special_of_cross hl cop (VariableOrbitOddStrongTests.cross lt hl hi cop sum good)

omit hp hq in
theorem witness_of_bad (sum : a^p+b^p≠0) (bad : ¬Good p q a b) :
    Witness p q (a^p+b^p) (a+b) := by
  by_contra no
  apply bad
  intro r pr eq div away
  have hm : q∣multiplicity (r:ℤ) (a^p+b^p) := by
    by_contra h
    exact no ⟨r,pr,eq,div,away,h⟩
  obtain ⟨k,hk⟩ := hm
  have fin : FiniteMultiplicity (r:ℤ) (a^p+b^p) :=
    Int.finiteMultiplicity_iff.mpr ⟨by simpa using pr.ne_one,sum⟩
  obtain ⟨t,e,d⟩ := fin.exists_eq_pow_mul_and_not_dvd
  exact ⟨k,t,by rw [←hk]; exact e,d⟩

theorem primitive (lt : q<p) (hl : 2<q) (hi : q≤7)
    (cop : IsCoprime a b) (sum : a^p+b^p≠0) (h : ¬Special q a b) :
    Witness p q (a^p+b^p) (a+b) :=
  witness_of_bad sum (fun g => h (special lt hl hi cop sum g))

#print axioms special
#print axioms primitive

end
end Proofs.Beal.VariableOrbitOddStrongPrime
